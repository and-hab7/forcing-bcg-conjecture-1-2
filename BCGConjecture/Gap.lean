module

public import BCGConjecture.Basic

/-!
# A minimal counterexample

`CE κ g E A D`: the graph `E` between the rows `A` and the columns `D` is a counterexample to `oneside` for
`k = κ + 2` with `F(m,n,k) - 1 - g` edges, and `oneside` holds for all smaller graphs.
-/

@[expose] public section

open Finset

namespace BCGConjecture

structure CE (κ g : ℕ) (E : Rel) (A D : Finset ℕ) : Prop where
  hκ : 1 ≤ κ
  hmn : A.card ≤ D.card
  fi : Fi E A D
  hB : κ + 2 ≤ B E A D
  he : 2 * (edges E A D : ℤ) = F2 A.card D.card (κ + 2) - 2 - 2 * g
  ih : ∀ (E' : Rel) (A' D' : Finset ℕ) (k' : ℕ), A'.card ≤ D'.card → Fi E' A' D' → k' ≤ B E' A' D' →
    (k' < κ + 2 ∨ k' = κ + 2 ∧ (A'.card + D'.card < A.card + D.card ∨
      (A'.card + D'.card = A.card + D.card ∧ edges E' A' D' < edges E A D))) →
    F2 A'.card D'.card k' ≤ 2 * edges E' A' D'

/-- the bound `V` for the weight of a removable class, that is, a class whose deletion leaves a graph with a covering;
the weight of rows `P` and columns `Q` is the number of edges at `P` plus the number at `Q`, minus `(κ - 1) |P|` -/
def V (κ g n : ℤ) : ℤ := n - κ - 1 - g
/-- the number `λ`, a lower bound for the weight of adjacent pairs (`CE.gap_adj`) -/
def Lm (κ g m n : ℤ) : ℤ := κ + 1 + (κ - 1) * g + (1 + g) * (n - m)

/-- weight of the pair of a row and a column -/
noncomputable def wt (κ : ℕ) (E : Rel) (A D : Finset ℕ) (x y : ℕ) : ℤ :=
  (dg E D x : ℤ) + dg (tr E) A y - (κ - 1)

variable {E : Rel} {A D P Q Z S : Finset ℕ} {κ g l : ℕ} {f c : ℕ → ℕ}

theorem Fsplit (m n z k₁ k₂ : ℤ) :
    2 * (z * (n - z)) + F2 z z k₁ + F2 (m - z) (n - z) k₂
      = F2 m n (k₁ + k₂) + 2 * ((z - k₁) * (n - z - k₂)) := by
  unfold F2; ring

theorem image_eq_sdiff (hf : Mat E A D f) (hZ : Z ⊆ A) (hS : S ⊆ D) (hE : ∀ z ∈ Z, ∀ s ∈ S, E z s)
    (hc : D.card ≤ Z.card + S.card) : Z.image f = D \ S := by
  have h1 : Z.image f ⊆ D \ S := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact mem_sdiff.mpr ⟨hf.2.1 z (hZ hz), fun hs => hf.2.2 z (hZ hz) (hE z hz _ hs)⟩
  refine eq_of_subset_of_card_le h1 ?_
  rw [card_image_of_injOn (hf.1.mono (by exact_mod_cast hZ)), card_sdiff_of_subset hS]
  omega

/-- completely joined sets of rows and columns are small -/
theorem CE.noJoin (h : CE κ g E A D) (hZ : Z ⊆ A) (hS : S ⊆ D) (hZ0 : Z.Nonempty) (hS0 : S.Nonempty)
    (hE : ∀ z ∈ Z, ∀ s ∈ S, E z s) : Z.card + S.card < D.card := by
  by_contra hc
  push Not at hc
  obtain ⟨f, hf⟩ := h.fi
  have hle := hf.joined_le hZ hS hE
  have him := image_eq_sdiff hf hZ hS hE hc
  have hz0 := hZ0.card_pos
  have hs0 := hS0.card_pos
  have hzA := card_le_card hZ
  have hsD := card_le_card hS
  have cD : (D \ S).card = Z.card := by rw [card_sdiff_of_subset hS]; omega
  have cA : (A \ Z).card = A.card - Z.card := card_sdiff_of_subset hZ
  have hmn := h.hmn
  have f1 : Fi E Z (D \ S) := ⟨f, hf.mono hZ fun i hi => him ▸ mem_image_of_mem f hi⟩
  have f2 : Fi E (A \ Z) S := ⟨f, hf.mono sdiff_subset fun i hi => by
    obtain ⟨hi, hiZ⟩ := mem_sdiff.mp hi
    by_contra hs
    have : f i ∈ Z.image f := him ▸ mem_sdiff.mpr ⟨hf.2.1 i hi, hs⟩
    obtain ⟨z, hz, hzi⟩ := mem_image.mp this
    exact hiZ (hf.1 (hZ hz) hi hzi ▸ hz)⟩
  have hBB : κ + 2 ≤ B E Z (D \ S) + B E (A \ Z) S := by
    refine h.hB.trans (B_le ?_)
    have := f1.covB.union f2.covB sdiff_disjoint
    rwa [union_sdiff_of_subset hZ, sdiff_union_of_subset hS] at this
  obtain ⟨k₁, k₂, hk, hk1, hk2⟩ : ∃ k₁ k₂, k₁ + k₂ = κ + 2 ∧ k₁ ≤ B E Z (D \ S) ∧ k₂ ≤ B E (A \ Z) S :=
    ⟨min (κ + 2) (B E Z (D \ S)), κ + 2 - min (κ + 2) (B E Z (D \ S)), by omega, by omega, by omega⟩
  have b1 := f1.B_le_card
  have b2 := f2.B_le_card
  have i1 := h.ih E Z (D \ S) k₁ (by omega) f1 hk1 (by omega)
  have i2 := h.ih E (A \ Z) S k₂ (by omega) f2 hk2 (by omega)
  have e1 := edges_split_left (E := E) (D := D) hZ
  have e2 := edges_split_right (E := E) (A := Z) hS
  have e3 := edges_mono (E := E) (subset_refl (A \ Z)) hS
  have e4 := edges_full hE
  have hs : (S.card : ℤ) = D.card - Z.card := by omega
  have ha : ((A \ Z).card : ℤ) = A.card - Z.card := by omega
  have key := Fsplit A.card D.card Z.card k₁ k₂
  have hk' : (k₁ : ℤ) + k₂ = κ + 2 := by exact_mod_cast hk
  have pr : (0 : ℤ) ≤ (Z.card - k₁) * (D.card - Z.card - k₂) :=
    mul_nonneg (by omega) (by omega)
  have he := h.he
  rw [cD] at i1
  rw [ha, hs] at i2
  have e4' : (edges E Z S : ℤ) = Z.card * (D.card - Z.card) := by rw [e4]; push_cast; rw [hs]
  rw [hk'] at key
  omega

theorem CE.card_lt (h : CE κ g E A D) : κ + 2 ≤ A.card := h.hB.trans h.fi.B_le_card

/-- deleting a set of rows and columns without edges between them -/
theorem edges_delete_indep (hP : P ⊆ A) (hQ : Q ⊆ D) (hE : ∀ x ∈ P, ∀ y ∈ Q, ¬ E x y) :
    edges E A D = edges E (A \ P) (D \ Q) + edges E P D + edges E A Q := by
  have := edges_delete (E := E) hP hQ
  rw [edges_none hE] at this; omega

/-- degree bound for the columns if there are fewer rows than columns -/
theorem CE.col_le (h : CE κ g E A D) (hlt : A.card < D.card) {y : ℕ} (hy : y ∈ D) :
    dg (tr E) A y + g ≤ κ := by
  have hD : (D.erase y).card = D.card - 1 := card_erase_of_mem hy
  have hfi : Fi E A (D.erase y) := by
    by_contra hc
    obtain ⟨Z, hZ, S, hS, hc, hE⟩ := hall hc
    have hS' := hS.trans (erase_subset y D)
    have h1 := card_le_card hZ
    have h2 := card_le_card hS
    have := h.noJoin hZ hS' (card_pos.mp (by omega)) (card_pos.mp (by omega)) hE
    omega
  have hB : κ + 2 ≤ B E A (D.erase y) :=
    h.hB.trans (B_le (hfi.covB.mono subset_rfl (erase_subset _ _) le_rfl))
  have i1 := h.ih E A (D.erase y) (κ + 2) (by omega) hfi hB (by omega)
  have e1 := edges_split_right (E := E) (A := A) (singleton_subset_iff.mpr hy)
  have e2 : edges E A {y} = dg (tr E) A y := by rw [← sum_tr]; simp
  rw [sdiff_singleton_eq_erase] at e1
  have he := h.he
  rw [hD] at i1
  have h3 : ((D.card - 1 : ℕ) : ℤ) = D.card - 1 := by omega
  rw [h3] at i1
  unfold F2 at *
  push_cast at *
  have e1' : (edges E A D : ℤ) = edges E A (D.erase y) + dg (tr E) A y := by rw [← e2]; exact_mod_cast e1
  have : (dg (tr E) A y : ℤ) + g ≤ κ := by linarith
  exact_mod_cast this

theorem sum_wt (hf : Set.InjOn f P) :
    ∑ i ∈ P, wt κ E A D i (f i) = edges E P D + edges E A (P.image f) - P.card * ((κ : ℤ) - 1) := by
  unfold wt
  rw [sum_sub_distrib, sum_add_distrib, ← sum_tr E A (P.image f), sum_image hf]
  unfold edges
  push_cast
  simp only [sum_const, nsmul_eq_mul]

/-- lower bound for the total weight of the pairs `(i, f i)` -/
theorem CE.total (h : CE κ g E A D) (hf : Set.InjOn f A) (hD : ∀ i ∈ A, f i ∈ D) :
    ((κ : ℤ) + 1) * V κ g D.card + Lm κ g A.card D.card ≤ ∑ i ∈ A, wt κ E A D i (f i) := by
  have him : A.image f ⊆ D := by
    intro y hy; obtain ⟨i, hi, rfl⟩ := mem_image.mp hy; exact hD i hi
  have hc : (A.image f).card = A.card := card_image_of_injOn hf
  have hc' : (D \ A.image f).card = D.card - A.card := by rw [card_sdiff_of_subset him, hc]
  have hmn := h.hmn
  rw [sum_wt hf]
  have e1 := edges_split_right (E := E) (A := A) him
  have e2 : (edges E A (D \ A.image f) : ℤ) ≤ (D.card - A.card) * (κ - g) := by
    rcases hmn.eq_or_lt with heq | hlt
    · have : D \ A.image f = ∅ := card_eq_zero.mp (by omega)
      rw [this, ← sum_tr, heq]; simp
    · rw [← sum_tr]
      push_cast
      calc (∑ y ∈ D \ A.image f, (dg (tr E) A y : ℤ)) ≤ ∑ y ∈ D \ A.image f, ((κ : ℤ) - g) := by
            refine sum_le_sum fun y hy => ?_
            have := h.col_le hlt (mem_sdiff.mp hy).1
            omega
        _ = (D.card - A.card) * (κ - g) := by
            rw [sum_const, hc', nsmul_eq_mul, Nat.cast_sub hmn]
  have he := h.he
  have e1' : (edges E A D : ℤ) = edges E A (D \ A.image f) + edges E A (A.image f) := by exact_mod_cast e1
  unfold F2 at he
  unfold V Lm
  nlinarith

theorem fiber (A : Finset ℕ) (c : ℕ → ℕ) (hc : ∀ i ∈ A, c i < l) (F : ℕ → ℤ) :
    ∑ i ∈ A, F i = ∑ j ∈ range l, ∑ i ∈ A.filter (fun i => c i = j), F i :=
  (sum_fiberwise_of_maps_to (fun i hi => mem_range.mpr (hc i hi)) F).symm

/-- deleting the class of colour `j` -/
theorem CovBy.removeClass (h : CovBy E A D (l + 1) f c) {j : ℕ} (hj : j < l + 1) :
    Cov E (A \ A.filter (fun i => c i = j)) (D \ (A.filter fun i => c i = j).image f) l := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hm : ∀ i ∈ A \ A.filter (fun i => c i = j), i ∈ A ∧ c i ≠ j := fun i hi => by
    simp only [mem_sdiff, mem_filter, not_and] at hi; exact ⟨hi.1, hi.2 hi.1⟩
  refine ⟨f, fun i => if c i = l then j else c i, h1.mono fun i hi => (hm i hi).1, ?_, ?_, ?_⟩
  · intro i hi
    refine mem_sdiff.mpr ⟨h2 i (hm i hi).1, fun hc => ?_⟩
    obtain ⟨i', hi', hii⟩ := mem_image.mp hc
    have hi' := mem_filter.mp hi'
    exact (hm i hi).2 (h1 hi'.1 (hm i hi).1 hii ▸ hi'.2)
  · intro i hi
    have := h3 i (hm i hi).1
    have := (hm i hi).2
    by_cases hc : c i = l
    · simp only [hc, ite_true]; omega
    · simp only [hc, ite_false]; omega
  · intro i hi i' hi' hc
    refine h4 i (hm i hi).1 i' (hm i' hi').1 ?_
    have := (hm i hi).2
    have := (hm i' hi').2
    by_cases h5 : c i = l <;> by_cases h6 : c i' = l <;> simp only [h5, h6, ite_true, ite_false] at hc ⊢ <;> omega

/-- if the rest satisfies the bound for `k - 1`, the weight of the class is at most `V` -/
theorem CE.weight_le (h : CE κ g E A D) (hP : P ⊆ A) (hQ : Q ⊆ D)
    (hE : ∀ x ∈ P, ∀ y ∈ Q, ¬ E x y)
    (hF : F2 (A.card - P.card) (D.card - P.card) (κ + 1) ≤ 2 * edges E (A \ P) (D \ Q)) :
    (edges E P D : ℤ) + edges E A Q - P.card * ((κ : ℤ) - 1) ≤ V κ g D.card := by
  have e1 := edges_delete_indep hP hQ hE
  have he := h.he
  have e1' : (edges E A D : ℤ) = edges E (A \ P) (D \ Q) + edges E P D + edges E A Q := by exact_mod_cast e1
  unfold F2 at *
  unfold V
  nlinarith

/-- the weight of a removable class is at most `V` (the empty class is allowed) -/
theorem CE.class_le (h : CE κ g E A D) (hP : P ⊆ A) (hQ : Q ⊆ D) (hc : P.card = Q.card)
    (hE : ∀ x ∈ P, ∀ y ∈ Q, ¬ E x y) (hfi : Fi E (A \ P) (D \ Q)) :
    (edges E P D : ℤ) + edges E A Q - P.card * ((κ : ℤ) - 1) ≤ V κ g D.card := by
  refine h.weight_le hP hQ hE ?_
  have hB : κ + 1 ≤ B E (A \ P) (D \ Q) := by
    have := h.hB.trans (B_le (hfi.covB.addClass hP hQ hc.le hE)); omega
  have cP := card_le_card hP
  have cQ := card_le_card hQ
  have c1 : (A \ P).card = A.card - P.card := card_sdiff_of_subset hP
  have c2 : (D \ Q).card = D.card - Q.card := card_sdiff_of_subset hQ
  have hmn := h.hmn
  have i1 := h.ih E (A \ P) (D \ Q) (κ + 1) (by omega) hfi hB (Or.inl (by omega))
  have c1' : ((A \ P).card : ℤ) = A.card - P.card := by omega
  have c2' : ((D \ Q).card : ℤ) = D.card - P.card := by omega
  rw [c1', c2'] at i1
  exact_mod_cast i1

theorem Mat.delete (hf : Mat E A D f) (hP : P ⊆ A) : Mat E (A \ P) (D \ P.image f) f :=
  hf.mono sdiff_subset fun i hi => by
    obtain ⟨hi, hiP⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨hf.2.1 i hi, fun hc => ?_⟩
    obtain ⟨z, hz, hzi⟩ := mem_image.mp hc
    exact hiP (hf.1 (hP hz) hi hzi ▸ hz)

theorem Mat.image_subset (hf : Mat E A D f) (hP : P ⊆ A) : P.image f ⊆ D := by
  intro y hy; obtain ⟨i, hi, rfl⟩ := mem_image.mp hy; exact hf.2.1 i (hP hi)

/-- the same for a part of a matching -/
theorem CE.sum_wt_le (h : CE κ g E A D) (hf : Mat E A D f) (hP : P ⊆ A)
    (hE : ∀ i ∈ P, ∀ j ∈ P, ¬ E i (f j)) : ∑ i ∈ P, wt κ E A D i (f i) ≤ V κ g D.card := by
  have hinj := hf.1.mono (show (P : Set ℕ) ⊆ A by exact_mod_cast hP)
  rw [sum_wt hinj]
  refine h.class_le hP (hf.image_subset hP) (card_image_of_injOn hinj).symm ?_ ⟨f, hf.delete hP⟩
  intro x hx y hy; obtain ⟨j, hj, rfl⟩ := mem_image.mp hy; exact hE x hx j hj

/-- there is a covering by `k = κ + 2` classes -/
theorem CE.cov (h : CE κ g E A D) : Cov E A D (κ + 2) := by
  by_contra hno
  have hB : κ + 3 ≤ B E A D := by
    by_contra hc; exact hno (h.fi.B_le_iff.mp (by omega))
  obtain ⟨l, hl⟩ : ∃ l, B E A D = l + 1 := ⟨B E A D - 1, by omega⟩
  obtain ⟨f, c, hfc⟩ := h.fi.covB
  rw [hl] at hfc
  have hcard := h.fi.B_le_card
  have hmn := h.hmn
  have hκ := h.hκ
  have key : ∀ j ∈ range (l + 1), ∑ i ∈ A.filter (fun i => c i = j), wt κ E A D i (f i)
      ≤ ∑ i ∈ A.filter (fun i => c i = j), (1 : ℤ) - 1 - g := by
    intro j hj
    have hj := mem_range.mp hj
    have hcov := hfc.removeClass hj
    set P := A.filter fun i => c i = j with hPdef
    have hP : P ⊆ A := filter_subset _ _
    have hinj := hfc.1.mono (show (P : Set ℕ) ⊆ A by exact_mod_cast hP)
    have hQ := hfc.mat.image_subset hP
    have hci : (P.image f).card = P.card := card_image_of_injOn hinj
    have h0 : 1 ≤ P.card := by
      by_contra hc
      have : P = ∅ := card_eq_zero.mp (by omega)
      rw [this] at hcov
      simp only [image_empty, sdiff_empty] at hcov
      have := B_le hcov; omega
    have hE : ∀ x ∈ P, ∀ y ∈ P.image f, ¬ E x y := by
      intro x hx y hy; obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
      have hx := mem_filter.mp hx; have hi := mem_filter.mp hi
      exact hfc.2.2.2 x hx.1 i hi.1 (hx.2.trans hi.2.symm)
    have hB' : κ + 2 ≤ B E (A \ P) (D \ P.image f) := by
      have := B_le (hcov.fi.covB.addClass hP hQ hci.ge hE); omega
    have cP := card_le_card hP
    have cQ := card_le_card hQ
    have c1 : (A \ P).card = A.card - P.card := card_sdiff_of_subset hP
    have c2 : (D \ P.image f).card = D.card - P.card := by rw [card_sdiff_of_subset hQ, hci]
    have i1 := h.ih E _ _ (κ + 2) (by omega) hcov.fi hB' (by omega)
    have c1' : ((A \ P).card : ℤ) = A.card - P.card := by omega
    have c2' : ((D \ P.image f).card : ℤ) = D.card - P.card := by omega
    rw [c1', c2'] at i1
    have e1 := edges_delete_indep hP hQ hE
    have e1' : (edges E A D : ℤ) = edges E (A \ P) (D \ P.image f) + edges E P D + edges E A (P.image f) := by
      exact_mod_cast e1
    have he := h.he
    rw [sum_wt hinj, sum_const, nsmul_eq_mul, mul_one]
    unfold F2 at *
    push_cast at *
    nlinarith
  have ht := h.total hfc.1 hfc.2.1
  rw [fiber A c hfc.2.2.1] at ht
  have h1 := ht.trans (sum_le_sum key)
  rw [sum_sub_distrib, sum_sub_distrib, ← fiber A c hfc.2.2.1 (fun _ => (1 : ℤ))] at h1
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at h1
  unfold V Lm at h1
  push_cast at h1
  have hm : (κ : ℤ) + 3 ≤ A.card := by omega
  have hl' : (κ : ℤ) + 3 ≤ l + 1 := by omega
  have hmn' : (A.card : ℤ) ≤ D.card := by exact_mod_cast hmn
  have hκ' : (1 : ℤ) ≤ κ := by exact_mod_cast hκ
  have hg : (0 : ℤ) ≤ g := by positivity
  nlinarith [mul_nonneg hg (sub_nonneg.mpr hmn'), mul_le_mul_of_nonneg_right hl' hg,
    mul_nonneg (by linarith : (0 : ℤ) ≤ κ) (sub_nonneg.mpr hmn'),
    mul_le_mul_of_nonneg_left hm (by linarith : (0 : ℤ) ≤ κ), mul_nonneg hg (by linarith : (0 : ℤ) ≤ κ)]

/-- `λ ≤ V` -/
theorem CE.lam_le (h : CE κ g E A D) : Lm κ g A.card D.card ≤ V κ g D.card := by
  obtain ⟨f, c, hfc⟩ := h.cov
  have key : ∀ j ∈ range (κ + 1 + 1), ∑ i ∈ A.filter (fun i => c i = j), wt κ E A D i (f i) ≤ V κ g D.card := by
    intro j hj
    refine h.sum_wt_le hfc.mat (filter_subset _ _) ?_
    intro x hx i hi
    have hx := mem_filter.mp hx; have hi := mem_filter.mp hi
    exact hfc.2.2.2 x hx.1 i hi.1 (hx.2.trans hi.2.symm)
  have ht := h.total hfc.1 hfc.2.1
  rw [fiber A c hfc.2.2.1] at ht
  have h1 := ht.trans (sum_le_sum key)
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

theorem CE.lam_pos (h : CE κ g E A D) : (κ : ℤ) + 1 ≤ Lm κ g A.card D.card := by
  have h1 : (1 : ℤ) ≤ κ := by exact_mod_cast h.hκ
  have h2 : (A.card : ℤ) ≤ D.card := by exact_mod_cast h.hmn
  have h3 : (0 : ℤ) ≤ g := by positivity
  unfold Lm
  have := mul_nonneg (sub_nonneg.mpr h1) h3
  have := mul_nonneg (by linarith : (0 : ℤ) ≤ 1 + g) (sub_nonneg.mpr h2)
  linarith

theorem CE.V_pos (h : CE κ g E A D) : (κ : ℤ) + 1 ≤ V κ g D.card := h.lam_pos.trans h.lam_le

/-- deleting a row and a column leaves a graph with a covering -/
theorem CE.fi_erase (h : CE κ g E A D) {x y : ℕ} (hx : x ∈ A) (hy : y ∈ D) : Fi E (A.erase x) (D.erase y) := by
  by_contra hc
  obtain ⟨Z, hZ, S, hS, hc, hE⟩ := hall hc
  have hmn := h.hmn
  have h1 := card_le_card hZ
  have h2 := card_le_card hS
  have h3 := card_erase_of_mem hx
  have h4 := card_erase_of_mem hy
  have h5 := card_pos.mpr ⟨x, hx⟩
  have := h.noJoin (hZ.trans (erase_subset _ _)) (hS.trans (erase_subset _ _)) (card_pos.mp (by omega))
    (card_pos.mp (by omega)) hE
  omega

/-- the weight of a pair that is not adjacent is at most `V` -/
theorem CE.wt_le (h : CE κ g E A D) {x y : ℕ} (hx : x ∈ A) (hy : y ∈ D) (hE : ¬ E x y) :
    wt κ E A D x y ≤ V κ g D.card := by
  have := h.class_le (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy) (by simp)
    (by simpa using hE) (by simpa [sdiff_singleton_eq_erase] using h.fi_erase hx hy)
  have e2 : edges E A {y} = dg (tr E) A y := by rw [← sum_tr]; simp
  have e3 : edges E {x} D = dg E D x := by simp [edges]
  rw [e2, e3] at this
  unfold wt; simpa using this

/-- the weight of a pair that is not adjacent is at most `-g` or at least `λ` -/
theorem CE.gap_nonadj (h : CE κ g E A D) {x y : ℕ} (hx : x ∈ A) (hy : y ∈ D) (hE : ¬ E x y) :
    wt κ E A D x y ≤ -g ∨ Lm κ g A.card D.card ≤ wt κ E A D x y := by
  have hfi := h.fi_erase hx hy
  have hmn := h.hmn
  have c1 : (A.erase x).card = A.card - 1 := card_erase_of_mem hx
  have c2 : (D.erase y).card = D.card - 1 := card_erase_of_mem hy
  have c3 := card_pos.mpr ⟨x, hx⟩
  by_cases hB : κ + 2 ≤ B E (A.erase x) (D.erase y)
  · left
    have i1 := h.ih E _ _ (κ + 2) (by omega) hfi hB (by omega)
    have c1' : ((A.erase x).card : ℤ) = A.card - 1 := by omega
    have c2' : ((D.erase y).card : ℤ) = D.card - 1 := by omega
    rw [c1', c2'] at i1
    have e1 := edges_delete_indep (E := E) (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
      (by simpa using hE)
    have e2 : edges E A {y} = dg (tr E) A y := by rw [← sum_tr]; simp
    have e3 : edges E {x} D = dg E D x := by simp [edges]
    rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, e2, e3] at e1
    have e1' : (edges E A D : ℤ) = edges E (A.erase x) (D.erase y) + dg E D x + dg (tr E) A y := by
      exact_mod_cast e1
    have he := h.he
    unfold wt
    unfold F2 at *
    push_cast at *
    linarith
  · right
    obtain ⟨f₀, c, h1, h2, h3, h4⟩ : Cov E (A.erase x) (D.erase y) (κ + 1) := hfi.B_le_iff.mp (by omega)
    let f := Function.update f₀ x y
    have fx : f x = y := Function.update_self _ _ _
    have fo : ∀ i ∈ A.erase x, f i = f₀ i := fun i hi => Function.update_of_ne (ne_of_mem_erase hi) _ _
    have hA : A = insert x (A.erase x) := (insert_erase hx).symm
    have hf : Mat E A D f := by
      refine ⟨?_, ?_, ?_⟩
      · intro i hi j hj hij
        rw [mem_coe] at hi hj
        by_cases hix : i = x <;> by_cases hjx : j = x
        · rw [hix, hjx]
        · subst hix
          have hj' := mem_erase.mpr ⟨hjx, hj⟩
          rw [fx, fo j hj'] at hij
          exact absurd (hij ▸ h2 j hj') (by simp)
        · subst hjx
          have hi' := mem_erase.mpr ⟨hix, hi⟩
          rw [fx, fo i hi'] at hij
          exact absurd (hij ▸ h2 i hi') (by simp)
        · have hi' := mem_erase.mpr ⟨hix, hi⟩
          have hj' := mem_erase.mpr ⟨hjx, hj⟩
          rw [fo i hi', fo j hj'] at hij
          exact h1 hi' hj' hij
      · intro i hi
        by_cases hix : i = x
        · rw [hix, fx]; exact hy
        · have hi' := mem_erase.mpr ⟨hix, hi⟩
          rw [fo i hi']; exact mem_of_mem_erase (h2 i hi')
      · intro i hi
        by_cases hix : i = x
        · rw [hix, fx]; exact hE
        · have hi' := mem_erase.mpr ⟨hix, hi⟩
          rw [fo i hi']; exact h4 i hi' i hi' rfl
    have ht := h.total hf.1 hf.2.1
    rw [← add_sum_erase A _ hx, fx, fiber (A.erase x) c h3] at ht
    have key : ∀ j ∈ range (κ + 1), ∑ i ∈ (A.erase x).filter (fun i => c i = j), wt κ E A D i (f i)
        ≤ V κ g D.card := by
      intro j _
      refine h.sum_wt_le hf ((filter_subset _ _).trans (erase_subset _ _)) ?_
      intro i hi i' hi'
      have hi := mem_filter.mp hi; have hi' := mem_filter.mp hi'
      rw [fo i' hi'.1]
      exact h4 i hi.1 i' hi'.1 (hi.2.trans hi'.2.symm)
    have h5 := sum_le_sum key
    rw [sum_const, card_range, nsmul_eq_mul] at h5
    push_cast at h5
    linarith

end BCGConjecture
