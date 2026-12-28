module

public import BCGConjecture.Gap

/-!
# A minimal counterexample: the weight of an adjacent pair
-/

@[expose] public section

open Finset

namespace BCGConjecture

variable {E : Rel} {A D P Q Z S : Finset ℕ} {κ g l : ℕ} {f c : ℕ → ℕ} {x y x₂ : ℕ}

theorem swap_mem {a b i : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hi : i ∈ A) : Equiv.swap a b i ∈ A := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

/-- After deleting the edge `xy` the graph has a covering by `κ + 1` classes in which `x` and `y` are matched,
and `xy` is the only edge inside a class. -/
theorem CE.normalForm (h : CE κ g E A D) (hx : x ∈ A) (hy : y ∈ D) (hE : E x y) :
    ∃ f c : ℕ → ℕ, Set.InjOn f A ∧ (∀ i ∈ A, f i ∈ D) ∧ (∀ i ∈ A, c i < κ + 1) ∧ f x = y ∧
      ∀ i ∈ A, ∀ j ∈ A, c i = c j → E i (f j) → i = x ∧ j = x := by
  classical
  let E' : Rel := fun a b => E a b ∧ ¬ (a = x ∧ b = y)
  have hlt : edges E' A D < edges E A D := by
    unfold edges
    exact sum_lt_sum (fun i _ => dg_rel_mono fun b _ hb => hb.1)
      ⟨x, hx, dg_rel_lt (fun b _ hb => hb.1) hy hE fun hc => hc.2 ⟨rfl, rfl⟩⟩
  have hfi : Fi E' A D := by
    obtain ⟨f, h1, h2, h3⟩ := h.fi
    exact ⟨f, h1, h2, fun i hi hc => h3 i hi hc.1⟩
  have hB : B E' A D ≤ κ + 1 := by
    by_contra hc
    have i1 := h.ih E' A D (κ + 2) h.hmn hfi (by omega) (Or.inr ⟨rfl, Or.inr ⟨rfl, hlt⟩⟩)
    have he := h.he
    push_cast at i1
    omega
  obtain ⟨f₀, c, h1, h2, h3, h4⟩ := hfi.B_le_iff.mp hB
  obtain ⟨i, hi, x₀, hx₀, hc, hE₀⟩ : ∃ i ∈ A, ∃ j ∈ A, c i = c j ∧ E i (f₀ j) := by
    by_contra hno
    push Not at hno
    have := h.hB.trans (B_le ⟨f₀, c, h1, h2, h3, hno⟩); omega
  have hix : i = x ∧ f₀ x₀ = y := by
    by_contra hn; exact h4 i hi x₀ hx₀ hc ⟨hE₀, hn⟩
  obtain ⟨rfl, hfy⟩ := hix
  have hcs : ∀ j, c (Equiv.swap i x₀ j) = c j := fun j => by
    rw [Equiv.swap_apply_def]; split_ifs with h5 h6
    · rw [h5, hc]
    · rw [h6, hc]
    · rfl
  refine ⟨fun j => f₀ (Equiv.swap i x₀ j), c, ?_, fun j hj => h2 _ (swap_mem hi hx₀ hj), h3, ?_, ?_⟩
  · intro a ha b hb hab
    exact (Equiv.swap i x₀).injective (h1 (swap_mem hi hx₀ ha) (swap_mem hi hx₀ hb) hab)
  · simp [hfy]
  · intro a ha b hb hab hEab
    have hn : a = i ∧ f₀ (Equiv.swap i x₀ b) = y := by
      by_contra hn
      exact h4 a ha _ (swap_mem hi hx₀ hb) (hab.trans (hcs b).symm) ⟨hEab, hn⟩
    refine ⟨hn.1, ?_⟩
    have := h1 (swap_mem hi hx₀ hb) hx₀ (hn.2.trans hfy.symm)
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at this
    exact this

/-- the situation of `normalForm` -/
structure NF (κ : ℕ) (E : Rel) (A D : Finset ℕ) (x y : ℕ) (f c : ℕ → ℕ) : Prop where
  inj : Set.InjOn f A
  maps : ∀ i ∈ A, f i ∈ D
  col : ∀ i ∈ A, c i < κ + 1
  fx : f x = y
  only : ∀ i ∈ A, ∀ j ∈ A, c i = c j → E i (f j) → i = x ∧ j = x

/-- exchanging the partners of `x` and `x₂` gives a matching in the complement -/
theorem NF.swapMat (h : NF κ E A D x y f c) (hx : x ∈ A) (hx₂ : x₂ ∈ A)
    (h1 : ¬ E x (f x₂)) (h2 : ¬ E x₂ y) : Mat E A D (fun i => f (Equiv.swap x x₂ i)) := by
  refine ⟨?_, fun j hj => h.maps _ (swap_mem hx hx₂ hj), ?_⟩
  · intro a ha b hb hab
    exact (Equiv.swap x x₂).injective (h.inj (swap_mem hx hx₂ ha) (swap_mem hx hx₂ hb) hab)
  · intro i hi
    show ¬ E i (f (Equiv.swap x x₂ i))
    by_cases hix : i = x
    · rw [hix, Equiv.swap_apply_left]; exact h1
    · by_cases hi2 : i = x₂
      · rw [hi2, Equiv.swap_apply_right, h.fx]; exact h2
      · rw [Equiv.swap_apply_of_ne_of_ne hix hi2]
        exact fun hc => hix (h.only i hi i hi rfl hc).1

/-- Hall's theorem after deleting `P` and its partners: every other row or its partner is in the joined sets. -/
theorem NF.hall (h : NF κ E A D x y f c) (hx : x ∈ A) (hP : P ⊆ A) (hxP : x ∉ P)
    (hno : ¬ Fi E (A \ P) (D \ P.image f)) :
    ∃ Z ⊆ A \ P, ∃ S ⊆ D \ P.image f, (∀ z ∈ Z, ∀ s ∈ S, E z s) ∧ x ∈ Z ∧ y ∈ S ∧
      (Z.erase x).image f = (D \ P.image f) \ S := by
  classical
  obtain ⟨Z, hZ, S, hS, hc, hE⟩ := BCGConjecture.hall hno
  have hZA : ∀ z ∈ Z, z ∈ A := fun z hz => (mem_sdiff.mp (hZ hz)).1
  have hin : ∀ i ∈ A, i ∉ P → f i ∈ D \ P.image f := by
    intro i hi hiP
    refine mem_sdiff.mpr ⟨h.maps i hi, fun hc => ?_⟩
    obtain ⟨p, hp, hpi⟩ := mem_image.mp hc
    exact hiP (h.inj (hP hp) hi hpi ▸ hp)
  have hsub : (Z.erase x).image f ⊆ (D \ P.image f) \ S := by
    intro d hd
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hd
    obtain ⟨hzx, hz⟩ := mem_erase.mp hz
    refine mem_sdiff.mpr ⟨hin z (hZA z hz) (mem_sdiff.mp (hZ hz)).2, fun hs => ?_⟩
    exact hzx (h.only z (hZA z hz) z (hZA z hz) rfl (hE z hz _ hs)).1
  have hinj : Set.InjOn f (Z.erase x) := h.inj.mono fun z hz => hZA z (mem_of_mem_erase hz)
  have c1 := card_le_card hsub
  rw [card_image_of_injOn hinj, card_sdiff_of_subset hS] at c1
  have c2 := card_le_card hS
  have hxZ : x ∈ Z := by
    by_contra hn; rw [erase_eq_of_notMem hn] at c1; omega
  have c3 := card_erase_of_mem hxZ
  have c4 := card_pos.mpr ⟨x, hxZ⟩
  have heq : (Z.erase x).image f = (D \ P.image f) \ S := by
    refine eq_of_subset_of_card_le hsub ?_
    rw [card_image_of_injOn hinj, card_sdiff_of_subset hS]; omega
  refine ⟨Z, hZ, S, hS, hE, hxZ, ?_, heq⟩
  by_contra hyS
  have h5 : y ∈ (Z.erase x).image f := heq ▸ mem_sdiff.mpr ⟨h.fx ▸ hin x hx hxP, hyS⟩
  obtain ⟨z, hz, hzy⟩ := mem_image.mp h5
  exact ne_of_mem_erase hz (h.inj (hZA z (mem_of_mem_erase hz)) hx (hzy.trans h.fx.symm))

/-- if the class of `x` and `y` has another row, the rest of the class has weight at most `V` -/
theorem CE.rest_le (h : CE κ g E A D) (hx : x ∈ A) (hnf : NF κ E A D x y f c)
    (hx₂ : x₂ ∈ A) (hne : x₂ ≠ x) (hcx : c x₂ = c x) :
    ∑ i ∈ (A.filter fun i => c i = c x).erase x, wt κ E A D i (f i) ≤ V κ g D.card := by
  classical
  set P := (A.filter fun i => c i = c x).erase x with hPdef
  have hPm : ∀ i ∈ P, i ≠ x ∧ i ∈ A ∧ c i = c x := fun i hi => by
    rw [hPdef, mem_erase, mem_filter] at hi; exact hi
  have hP : P ⊆ A := fun i hi => (hPm i hi).2.1
  have hxP : x ∉ P := fun hc => (hPm x hc).1 rfl
  have hinj : Set.InjOn f P := hnf.inj.mono (by exact_mod_cast hP)
  have hQ : P.image f ⊆ D := by
    intro d hd; obtain ⟨i, hi, rfl⟩ := mem_image.mp hd; exact hnf.maps i (hP hi)
  have hci : (P.image f).card = P.card := card_image_of_injOn hinj
  have hEP : ∀ i ∈ P, ∀ d ∈ P.image f, ¬ E i d := by
    intro i hi d hd hE; obtain ⟨j, hj, rfl⟩ := mem_image.mp hd
    exact (hPm i hi).1 (hnf.only i (hP hi) j (hP hj) ((hPm i hi).2.2.trans (hPm j hj).2.2.symm) hE).1
  rw [sum_wt hinj]
  by_cases hfi : Fi E (A \ P) (D \ P.image f)
  · exact h.class_le hP hQ hci.symm hEP hfi
  refine h.weight_le hP hQ hEP ?_
  obtain ⟨Z, hZ, S, hS, hE, hxZ, hyS, heq⟩ := hnf.hall hx hP hxP hfi
  set U := (A \ P) \ Z with hU
  set T := (D \ P.image f) \ S with hT
  have hZA : ∀ z ∈ Z, z ∈ A ∧ z ∉ P := fun z hz => mem_sdiff.mp (hZ hz)
  have hUm : ∀ i ∈ U, (i ∈ A ∧ i ∉ P) ∧ i ∉ Z := fun i hi => by
    rw [hU, mem_sdiff, mem_sdiff] at hi; exact hi
  have hx2P : x₂ ∈ P := by rw [hPdef, mem_erase, mem_filter]; exact ⟨hne, hx₂, hcx⟩
  have hno : ∀ i ∈ A, i ≠ x → ¬ E i (f i) := fun i hi hix hc => hix (hnf.only i hi i hi rfl hc).1
  have hyP : y ∉ P.image f := (mem_sdiff.mp (hS hyS)).2
  -- the three partial coverings
  have m1 : Mat E (Z.erase x) T f := by
    refine ⟨hnf.inj.mono fun z hz => (hZA z (mem_of_mem_erase hz)).1, fun i hi => ?_, fun i hi => ?_⟩
    · rw [← heq]; exact mem_image_of_mem f hi
    · exact hno i (hZA i (mem_of_mem_erase hi)).1 (ne_of_mem_erase hi)
  have m2 : Mat E U (S.erase y) f := by
    have hUx : ∀ i ∈ U, i ≠ x := fun i hi hc => (hUm i hi).2 (hc ▸ hxZ)
    refine ⟨hnf.inj.mono fun z hz => (hUm z hz).1.1, fun i hi => ?_, fun i hi => hno i (hUm i hi).1.1 (hUx i hi)⟩
    have hi1 := hUm i hi
    refine mem_erase.mpr ⟨fun hc => hUx i hi (hnf.inj hi1.1.1 hx (hc.trans hnf.fx.symm)), ?_⟩
    by_contra hs
    have : f i ∈ (Z.erase x).image f := by
      rw [heq]
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hnf.maps i hi1.1.1, fun hc => ?_⟩, hs⟩
      obtain ⟨p, hp, hpi⟩ := mem_image.mp hc
      exact hi1.1.2 (hnf.inj (hP hp) hi1.1.1 hpi ▸ hp)
    obtain ⟨z, hz, hzi⟩ := mem_image.mp this
    have hz' := mem_of_mem_erase hz
    exact hi1.2 (hnf.inj (hZA z hz').1 hi1.1.1 hzi ▸ hz')
  have m3 : Cov E (insert x P) (insert y (P.image f)) 2 := by
    refine ⟨fun i => f (Equiv.swap x x₂ i), fun i => if i = x then 0 else 1, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      have hins : ∀ i ∈ insert x P, i ∈ A := fun i hi => by
        rcases mem_insert.mp hi with rfl | hi
        · exact hx
        · exact hP hi
      exact (Equiv.swap x x₂).injective (hnf.inj (swap_mem hx hx₂ (hins a ha)) (swap_mem hx hx₂ (hins b hb)) hab)
    · intro i hi
      have := swap_mem (mem_insert_self x P) (mem_insert_of_mem hx2P) hi
      show f (Equiv.swap x x₂ i) ∈ _
      rcases mem_insert.mp this with h5 | h5
      · rw [h5, hnf.fx]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_image_of_mem f h5)
    · intro i _; show (if i = x then 0 else 1) < 2; split_ifs <;> omega
    · intro i hi j hj hij
      show ¬ E i (f (Equiv.swap x x₂ j))
      by_cases hix : i = x <;> by_cases hjx : j = x <;> simp only [hix, hjx, ite_true, ite_false] at hij
      · rw [hix, hjx, Equiv.swap_apply_left]
        exact fun hc => hne (hnf.only x hx x₂ hx₂ hcx.symm hc).2
      · omega
      · omega
      · have hiP := (mem_insert.mp hi).resolve_left hix
        have hjP := (mem_insert.mp hj).resolve_left hjx
        intro hc
        refine hix (hnf.only i (hP hiP) _ (swap_mem hx hx₂ (hP hjP)) ?_ hc).1
        rw [(hPm i hiP).2.2, Equiv.swap_apply_def]
        split_ifs
        · rfl
        · exact (hPm j hjP).2.2.symm
  have f1 : Fi E (Z.erase x) T := ⟨f, m1⟩
  have f2 : Fi E U (S.erase y) := ⟨f, m2⟩
  have hBB : κ ≤ B E (Z.erase x) T + B E U (S.erase y) := by
    have d1 : Disjoint T (S.erase y) := by
      rw [disjoint_left]; intro d hd hd'; exact (mem_sdiff.mp hd).2 (mem_of_mem_erase hd')
    have d2 : Disjoint (T ∪ S.erase y) (insert y (P.image f)) := by
      rw [disjoint_left]; intro d hd hd'
      have hd1 : d ∉ P.image f ∧ d ≠ y := by
        rcases mem_union.mp hd with hd | hd
        · have := mem_sdiff.mp hd
          exact ⟨(mem_sdiff.mp this.1).2, fun hc => this.2 (hc ▸ hyS)⟩
        · exact ⟨(mem_sdiff.mp (hS (mem_of_mem_erase hd))).2, ne_of_mem_erase hd⟩
      rcases mem_insert.mp hd' with h5 | h5
      · exact hd1.2 h5
      · exact hd1.1 h5
    have hc := (f1.covB.union f2.covB d1).union m3 d2
    have : Cov E A D (B E (Z.erase x) T + B E U (S.erase y) + 2) := by
      refine hc.mono ?_ ?_ le_rfl
      · intro i hi
        by_cases hix : i = x
        · exact mem_union_right _ (hix ▸ mem_insert_self _ _)
        by_cases hiP : i ∈ P
        · exact mem_union_right _ (mem_insert_of_mem hiP)
        refine mem_union_left _ ?_
        by_cases hiZ : i ∈ Z
        · exact mem_union_left _ (mem_erase.mpr ⟨hix, hiZ⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hi, hiP⟩, hiZ⟩)
      · intro d hd
        rcases mem_union.mp hd with hd | hd
        · rcases mem_union.mp hd with hd | hd
          · exact (mem_sdiff.mp (mem_sdiff.mp hd).1).1
          · exact (mem_sdiff.mp (hS (mem_of_mem_erase hd))).1
        · rcases mem_insert.mp hd with rfl | hd
          · exact hnf.fx ▸ hnf.maps x hx
          · exact hQ hd
    have := h.hB.trans (B_le this); omega
  obtain ⟨k₁, k₂, hk, hk1, hk2⟩ : ∃ k₁ k₂, k₁ + k₂ = κ ∧ k₁ ≤ B E (Z.erase x) T ∧ k₂ ≤ B E U (S.erase y) :=
    ⟨min κ (B E (Z.erase x) T), κ - min κ (B E (Z.erase x) T), by omega, by omega, by omega⟩
  -- cardinalities
  have cP := card_le_card hP
  have cQ := card_le_card hQ
  have cA' : (A \ P).card = A.card - P.card := card_sdiff_of_subset hP
  have cD' : (D \ P.image f).card = D.card - P.card := by rw [card_sdiff_of_subset hQ, hci]
  have cZ := card_le_card hZ
  have cS := card_le_card hS
  have cU : U.card = (A \ P).card - Z.card := card_sdiff_of_subset hZ
  have cT : T.card = (D \ P.image f).card - S.card := card_sdiff_of_subset hS
  have cZx := card_erase_of_mem hxZ
  have cSy := card_erase_of_mem hyS
  have pZ := card_pos.mpr ⟨x, hxZ⟩
  have pS := card_pos.mpr ⟨y, hyS⟩
  have cTZ : (Z.erase x).card = T.card := by
    rw [← heq, card_image_of_injOn m1.1]
  have hmn := h.hmn
  have b1 := f1.B_le_card
  have b2 := f2.B_le_card
  have i1 := h.ih E _ _ k₁ (by omega) f1 hk1 (Or.inl (by omega))
  have i2 := h.ih E _ _ k₂ (by omega) f2 hk2 (Or.inl (by omega))
  -- edges
  have e1 := edges_split_left (E := E) (D := D \ P.image f) hZ
  have e2 := edges_split_right (E := E) (A := Z) hS
  rw [← hU] at e1
  rw [← hT] at e2
  have e3 := edges_mono (E := E) (erase_subset x Z) (subset_refl T)
  have e4 := edges_mono (E := E) (subset_refl U) ((erase_subset y S).trans hS)
  have e5 := edges_full hE
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = (Z.erase x).card := ⟨_, rfl⟩
  obtain ⟨n', hn'⟩ : ∃ n' : ℤ, n' = D.card - P.card := ⟨_, rfl⟩
  obtain ⟨m', hm'⟩ : ∃ m' : ℤ, m' = A.card - P.card := ⟨_, rfl⟩
  have q1 : (T.card : ℤ) = z := by omega
  have q2 : (Z.card : ℤ) = z + 1 := by omega
  have q3 : (S.card : ℤ) = n' - z := by omega
  have q4 : (U.card : ℤ) = m' - 1 - z := by omega
  have q5 : ((S.erase y).card : ℤ) = n' - 1 - z := by omega
  have e5' : (edges E Z S : ℤ) = (z + 1) * (n' - z) := by rw [e5]; push_cast; rw [q2, q3]
  rw [q1, ← hz] at i1
  rw [q4, q5] at i2
  have pr : (0 : ℤ) ≤ (z - k₁) * (n' - 1 - z - k₂) := mul_nonneg (by omega) (by omega)
  have key := Fsplit (m' - 1) (n' - 1) z k₁ k₂
  have hk' : (k₁ : ℤ) + k₂ = κ := by exact_mod_cast hk
  rw [hk'] at key
  have key2 : F2 m' n' (κ + 1) + 2 = F2 (m' - 1) (n' - 1) κ + 2 * n' := by unfold F2; ring
  have key3 : 2 * ((z + 1) * (n' - z)) = 2 * (z * (n' - 1 - z)) + 2 * n' := by ring
  rw [← hm', ← hn']
  have : (edges E (A \ P) (D \ P.image f) : ℤ) ≥ edges E Z S + edges E (Z.erase x) T + edges E U (S.erase y) := by
    omega
  linarith

/-- if `x` is adjacent to all columns without a partner, and every other row is adjacent to `y` or its partner to `x`,
then `deg x + deg y > n` -/
theorem seen_count (hf : Set.InjOn f A) (hD : ∀ i ∈ A, f i ∈ D) (hx : x ∈ A) (hfx : f x = y) (hE : E x y)
    (hout : ∀ d ∈ D, d ∉ A.image f → E x d) (hseen : ∀ i ∈ A, i ≠ x → E x (f i) ∨ E i y) :
    D.card + 1 ≤ dg E D x + dg (tr E) A y := by
  classical
  have him : A.image f ⊆ D := by
    intro d hd; obtain ⟨i, hi, rfl⟩ := mem_image.mp hd; exact hD i hi
  have h1 := dg_sdiff (E := E) him x
  have h2 : dg E (D \ A.image f) x = (D \ A.image f).card :=
    dg_full fun d hd => hout d (mem_sdiff.mp hd).1 (mem_sdiff.mp hd).2
  have h3 : dg E (A.image f) x = (A.filter fun i => E x (f i)).card := by
    unfold dg; rw [filter_image, card_image_of_injOn (hf.mono fun i hi => mem_coe.mpr (mem_filter.mp (mem_coe.mp hi)).1)]
  have h4 : dg (tr E) A y = (A.filter fun i => E i y).card := rfl
  have h5 := card_union_add_card_inter (A.filter fun i => E x (f i)) (A.filter fun i => E i y)
  have h6 : A ⊆ (A.filter fun i => E x (f i)) ∪ (A.filter fun i => E i y) := by
    intro i hi
    by_cases hix : i = x
    · subst hix; exact mem_union_right _ (mem_filter.mpr ⟨hi, hE⟩)
    · rcases hseen i hi hix with h7 | h7
      · exact mem_union_left _ (mem_filter.mpr ⟨hi, h7⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi, h7⟩)
  have h7 : 0 < ((A.filter fun i => E x (f i)) ∩ (A.filter fun i => E i y)).card :=
    card_pos.mpr ⟨x, mem_inter.mpr ⟨mem_filter.mpr ⟨hx, hfx ▸ hE⟩, mem_filter.mpr ⟨hx, hE⟩⟩⟩
  have h8 := card_le_card h6
  have h9 : (D \ A.image f).card = D.card - A.card := by rw [card_sdiff_of_subset him, card_image_of_injOn hf]
  have h10 := card_le_card_of_injOn f hD hf
  omega

/-- the weight of an adjacent pair is at least `λ` -/
theorem CE.gap_adj (h : CE κ g E A D) (hx : x ∈ A) (hy : y ∈ D) (hE : E x y) :
    Lm κ g A.card D.card ≤ wt κ E A D x y := by
  classical
  obtain ⟨f, c, hf1, hf2, hc, hfx, honly⟩ := h.normalForm hx hy hE
  have hnf : NF κ E A D x y f c := ⟨hf1, hf2, hc, hfx, honly⟩
  have hVpos := h.V_pos
  have ht := h.total hf1 hf2
  rw [fiber A c hc, ← add_sum_erase (range (κ + 1)) _ (mem_range.mpr (hc x hx))] at ht
  have hcard : ((range (κ + 1)).erase (c x)).card = κ := by
    rw [card_erase_of_mem (mem_range.mpr (hc x hx)), card_range]; rfl
  have hxf : x ∈ A.filter (fun i => c i = c x) := mem_filter.mpr ⟨hx, rfl⟩
  rw [← add_sum_erase _ _ hxf, hfx] at ht
  -- classes other than the one of `x` are independent
  have hind : ∀ j ∈ (range (κ + 1)).erase (c x), ∀ i ∈ A.filter (fun i => c i = j),
      i ∈ A ∧ c i = j ∧ i ≠ x := by
    intro j hj i hi
    have hi := mem_filter.mp hi
    exact ⟨hi.1, hi.2, fun hix => ne_of_mem_erase hj (hix ▸ hi.2).symm⟩
  by_cases h2 : ∃ x₂ ∈ A, x₂ ≠ x ∧ c x₂ = c x
  · obtain ⟨x₂, hx₂, hne, hcx⟩ := h2
    have h3 := h.rest_le hx hnf hx₂ hne hcx
    have hm := hnf.swapMat hx hx₂ (fun hc => hne (honly x hx x₂ hx₂ hcx.symm hc).2)
      (fun hc => hne (honly x₂ hx₂ x hx hcx (hfx.symm ▸ hc)).1)
    have key : ∀ j ∈ (range (κ + 1)).erase (c x),
        ∑ i ∈ A.filter (fun i => c i = j), wt κ E A D i (f i) ≤ V κ g D.card := by
      intro j hj
      have hs : ∀ i ∈ A.filter (fun i => c i = j), f (Equiv.swap x x₂ i) = f i := by
        intro i hi
        obtain ⟨_, h5, h6⟩ := hind j hj i hi
        rw [Equiv.swap_apply_of_ne_of_ne h6]
        exact fun hc => ne_of_mem_erase hj (by rw [← h5, hc, hcx])
      have := h.sum_wt_le hm (filter_subset (fun i => c i = j) A) (by
        intro i hi i' hi'
        rw [hs i' hi']
        obtain ⟨a1, a2, a3⟩ := hind j hj i hi
        obtain ⟨b1, b2, _⟩ := hind j hj i' hi'
        exact fun hc => a3 (honly i a1 i' b1 (a2.trans b2.symm) hc).1)
      rwa [sum_congr rfl fun i hi => by rw [hs i hi]] at this
    have h4 := sum_le_sum key
    rw [sum_const, hcard, nsmul_eq_mul] at h4
    linarith
  · push Not at h2
    by_contra hlt
    push Not at hlt
    have hemp : (A.filter fun i => c i = c x).erase x = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro i hi
      obtain ⟨h5, h6⟩ := mem_erase.mp hi
      have h6 := mem_filter.mp h6
      exact h2 i h6.1 h5 h6.2
    rw [hemp, sum_empty] at ht
    -- if class `j` has weight more than `V`, then every other row outside it is adjacent to `y` or its partner to `x`,
    -- but this fails for some row of class `j`
    have claim : ∀ j ∈ (range (κ + 1)).erase (c x),
        V κ g D.card < ∑ i ∈ A.filter (fun i => c i = j), wt κ E A D i (f i) →
        (∀ i ∈ A, i ≠ x → c i ≠ j → E x (f i) ∨ E i y) ∧
        (∃ i ∈ A, c i = j ∧ ¬ E x (f i) ∧ ¬ E i y) ∧
        ∑ i ∈ A.filter (fun i => c i = j), wt κ E A D i (f i) ≤ 2 * V κ g D.card := by
      intro j hj hgt
      set P := A.filter (fun i => c i = j) with hPdef
      have hP : P ⊆ A := filter_subset _ _
      have hxP : x ∉ P := fun hc => (hind j hj x hc).2.2 rfl
      have hinj : Set.InjOn f P := hf1.mono (by exact_mod_cast hP)
      have hQ : P.image f ⊆ D := by
        intro d hd; obtain ⟨i, hi, rfl⟩ := mem_image.mp hd; exact hf2 i (hP hi)
      have hEP : ∀ i ∈ P, ∀ i' ∈ P, ¬ E i (f i') := by
        intro i hi i' hi' hc
        obtain ⟨a1, a2, a3⟩ := hind j hj i hi
        obtain ⟨b1, b2, _⟩ := hind j hj i' hi'
        exact a3 (honly i a1 i' b1 (a2.trans b2.symm) hc).1
      have hno : ¬ Fi E (A \ P) (D \ P.image f) := by
        intro hfi
        have := h.class_le hP hQ (card_image_of_injOn hinj).symm (by
          intro i hi d hd; obtain ⟨i', hi', rfl⟩ := mem_image.mp hd; exact hEP i hi i' hi') hfi
        rw [sum_wt hinj] at hgt
        linarith
      obtain ⟨Z, hZ, S, hS, hZS, hxZ, hyS, heq⟩ := hnf.hall hx hP hxP hno
      have hin : ∀ i ∈ A, i ∉ P → f i ∈ D \ P.image f := by
        intro i hi hiP
        refine mem_sdiff.mpr ⟨hf2 i hi, fun hc => ?_⟩
        obtain ⟨p, hp, hpi⟩ := mem_image.mp hc
        exact hiP (hf1 (hP hp) hi hpi ▸ hp)
      have s1 : ∀ i ∈ A, i ≠ x → c i ≠ j → E x (f i) ∨ E i y := by
        intro i hi _ hij
        have hiP : i ∉ P := fun hc => hij (mem_filter.mp hc).2
        by_cases hs : f i ∈ S
        · exact Or.inl (hZS x hxZ _ hs)
        · right
          have : f i ∈ (Z.erase x).image f := heq ▸ mem_sdiff.mpr ⟨hin i hi hiP, hs⟩
          obtain ⟨z, hz, hzi⟩ := mem_image.mp this
          have hz := mem_of_mem_erase hz
          exact hZS i (hf1 (mem_sdiff.mp (hZ hz)).1 hi hzi ▸ hz) y hyS
      have s2 : ∃ i ∈ A, c i = j ∧ ¬ E x (f i) ∧ ¬ E i y := by
        by_contra hall
        push Not at hall
        have := seen_count hf1 hf2 hx hfx hE (by
          intro d hd hdA
          refine hZS x hxZ d ?_
          by_contra hs
          have hdP : d ∈ D \ P.image f := mem_sdiff.mpr ⟨hd, fun hc => hdA (image_subset_image hP hc)⟩
          have : d ∈ (Z.erase x).image f := heq ▸ mem_sdiff.mpr ⟨hdP, hs⟩
          obtain ⟨z, hz, hzi⟩ := mem_image.mp this
          exact hdA (mem_image.mpr ⟨z, (mem_sdiff.mp (hZ (mem_of_mem_erase hz))).1, hzi⟩)) (by
          intro i hi hix
          by_cases hij : c i = j
          · by_cases h5 : E x (f i)
            · exact Or.inl h5
            · exact Or.inr (hall i hi hij h5)
          · exact s1 i hi hix hij)
        have hl := h.lam_le
        have h6 : (D.card : ℤ) + 1 ≤ dg E D x + dg (tr E) A y := by exact_mod_cast this
        unfold wt at hlt
        unfold V at hl
        linarith
      refine ⟨s1, s2, ?_⟩
      obtain ⟨i₀, hi₀, hci₀, h5, h6⟩ := s2
      have hi₀P : i₀ ∈ P := mem_filter.mpr ⟨hi₀, hci₀⟩
      have hne : i₀ ≠ x := (hind j hj i₀ hi₀P).2.2
      have hm := hnf.swapMat hx hi₀ h5 h6
      have hs : ∀ i ∈ P.erase i₀, f (Equiv.swap x i₀ i) = f i := by
        intro i hi
        obtain ⟨h7, h8⟩ := mem_erase.mp hi
        rw [Equiv.swap_apply_of_ne_of_ne (hind j hj i h8).2.2 h7]
      have h9 := h.sum_wt_le hm ((erase_subset i₀ P).trans hP) (by
        intro i hi i' hi'
        rw [hs i' hi']
        exact hEP i (mem_of_mem_erase hi) i' (mem_of_mem_erase hi'))
      rw [sum_congr rfl fun i hi => by rw [hs i hi]] at h9
      have h10 := h.wt_le hi₀ (hf2 i₀ hi₀) (hEP i₀ hi₀P i₀ hi₀P)
      rw [← add_sum_erase P _ hi₀P]
      linarith
    set R := (range (κ + 1)).erase (c x) with hR
    obtain ⟨l, hl, hlgt⟩ : ∃ j ∈ R, V κ g D.card < ∑ i ∈ A.filter (fun i => c i = j), wt κ E A D i (f i) := by
      by_contra hall
      push Not at hall
      have h4 := sum_le_sum hall
      rw [sum_const, hcard, nsmul_eq_mul] at h4
      linarith
    obtain ⟨l', hl', hl'gt⟩ : ∃ j ∈ R.erase l,
        V κ g D.card < ∑ i ∈ A.filter (fun i => c i = j), wt κ E A D i (f i) := by
      by_contra hall
      push Not at hall
      have h4 := sum_le_sum hall
      have h5 := (claim l hl hlgt).2.2
      have hκ := h.hκ
      rw [sum_const, card_erase_of_mem hl, hcard, nsmul_eq_mul, Nat.cast_sub hκ] at h4
      rw [← add_sum_erase R _ hl] at ht
      push_cast at h4
      linarith
    obtain ⟨hne, hl'R⟩ := mem_erase.mp hl'
    obtain ⟨i, hi, hci, h5, h6⟩ := (claim l' hl'R hl'gt).2.1
    have hix : i ≠ x := (hind l' hl'R i (mem_filter.mpr ⟨hi, hci⟩)).2.2
    rcases (claim l hl hlgt).1 i hi hix (hci ▸ hne) with h7 | h7
    · exact h5 h7
    · exact h6 h7

end BCGConjecture
