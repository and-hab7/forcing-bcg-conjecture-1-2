module

public import BCGConjecture.High

/-!
# Covering the high vertices
-/

@[expose] public section

open Finset

namespace BCGConjecture

variable {E : Rel} {A D H K P Q Z S A₁ D₁ H₀ : Finset ℕ} {κ g p q vX vY a : ℕ} {x y : ℕ} {f f' : ℕ → ℕ}

/-- low rows and columns can be added in pairs -/
theorem Sp.extend (s : Sp κ g p q vX vY E A D H K) (r : ℕ) :
    ∀ A₁ D₁ : Finset ℕ, A₁ ⊆ A → D₁ ⊆ D → H ⊆ A₁ → K ⊆ D₁ → A₁.card = D₁.card → A.card = A₁.card + r →
      Cov E A₁ D₁ (κ + 1) → Cov E A D (κ + 1) := by
  induction r with
  | zero =>
    intro A₁ D₁ hA hD _ _ hc hr hcov
    have h1 := s.ce.eq
    rw [← eq_of_subset_of_card_le hA (by omega), ← eq_of_subset_of_card_le hD (by omega)]
    exact hcov
  | succ r ih =>
    intro A₁ D₁ hA hD hH hK hc hr hcov
    have h1 := s.ce.eq
    obtain ⟨x, hx, hxA⟩ : ∃ x ∈ A, x ∉ A₁ := by
      by_contra hno; push Not at hno
      have := card_le_card (show A ⊆ A₁ from hno); omega
    obtain ⟨y, hy, hyD⟩ : ∃ y ∈ D, y ∉ D₁ := by
      by_contra hno; push Not at hno
      have := card_le_card (show D ⊆ D₁ from hno); omega
    have hx' : x ∈ A \ H := mem_sdiff.mpr ⟨hx, fun h => hxA (hH h)⟩
    have hy' : y ∈ D \ K := mem_sdiff.mpr ⟨hy, fun h => hyD (hK h)⟩
    have h2 := s.lowR x hx'
    have h3 := s.lowC y hy'
    have h4 := dg_mono (E := E) hD x
    have h5 := dg_mono (E := tr E) hA y
    have h6 := s.hpq
    refine ih (insert x A₁) (insert y D₁) (insert_subset hx hA) (insert_subset hy hD)
      (hH.trans (subset_insert _ _)) (hK.trans (subset_insert _ _)) ?_ ?_
      (hcov.insertPair hxA hyD (s.split x hx' y hy') (by omega))
    · rw [card_insert_of_notMem hxA, card_insert_of_notMem hyD, hc]
    · rw [card_insert_of_notMem hxA]; omega

/-- coverings of `H` by low columns and of `K` by low rows need at least `k` classes together -/
theorem Sp.finish (s : Sp κ g p q vX vY E A D H K) {k₁ k₂ : ℕ} (h1 : Cov E H (D \ K) k₁)
    (h2 : Cov (tr E) K (A \ H) k₂) : κ + 2 ≤ k₁ + k₂ := by
  by_contra hlt
  obtain ⟨D₁, hD₁, cD, c1⟩ := h1.tight
  obtain ⟨A₁, hA₁, cA, c2⟩ := h2.tight
  have c3 : Cov E A₁ K k₂ := c2.flip cA.le
  have d1 : Disjoint H A₁ := by
    rw [disjoint_left]; intro i hi hi'; exact (mem_sdiff.mp (hA₁ hi')).2 hi
  have d2 : Disjoint D₁ K := by
    rw [disjoint_left]; intro i hi hi'; exact (mem_sdiff.mp (hD₁ hi)).2 hi'
  have hc := (c1.union c3 d2).mono subset_rfl subset_rfl (show k₁ + k₂ ≤ κ + 1 by omega)
  have hA : H ∪ A₁ ⊆ A := union_subset s.hH (hA₁.trans sdiff_subset)
  have := s.extend (A.card - (H ∪ A₁).card) (H ∪ A₁) (D₁ ∪ K) hA
    (union_subset (hD₁.trans sdiff_subset) s.hK) subset_union_left subset_union_right
    (by rw [card_union_of_disjoint d1, card_union_of_disjoint d2]; omega)
    (by have := card_le_card hA; omega) hc
  have := s.ce.hB.trans (B_le this)
  omega

/-- if `H₀` and `K` are completely joined, such coverings need at most `k - 1` classes together -/
theorem Sp.joined (s : Sp κ g p q vX vY E A D H K) (hH₀ : H₀ ⊆ H) (hE : ∀ x ∈ H₀, ∀ y ∈ K, E x y)
    (h1 : Fi E H₀ (D \ K)) (h2 : Fi (tr E) K (A \ H)) :
    B E H₀ (D \ K) + B (tr E) K (A \ H) ≤ κ + 1 := by
  by_contra hlt
  obtain ⟨k₁, k₂, hk, hk1, hk2⟩ : ∃ k₁ k₂, k₁ + k₂ = κ + 2 ∧ k₁ ≤ B E H₀ (D \ K) ∧ k₂ ≤ B (tr E) K (A \ H) :=
    ⟨min (κ + 2) (B E H₀ (D \ K)), κ + 2 - min (κ + 2) (B E H₀ (D \ K)), by omega, by omega, by omega⟩
  have b1 := h1.B_le_card
  have b2 := h2.B_le_card
  have cH := card_le_card s.hH
  have cK := card_le_card s.hK
  have cH₀ := card_le_card hH₀
  have cN := s.cN
  have cM := s.cM
  have ht := s.t_ge
  have hn := s.n_eq
  have i1 := s.ce.ih E H₀ (D \ K) k₁ (by omega) h1 hk1 (by omega)
  have i2 := s.ce.ih (tr E) K (A \ H) k₂ (by omega) h2 hk2 (by omega)
  rw [edges_tr] at i2
  have e1 := edges_split_left (E := E) (D := D) s.hH
  have e2 := edges_split_left (E := E) (D := D) hH₀
  have e3 := edges_split_right (E := E) (A := H₀) s.hK
  have e4 := edges_mono (E := E) (subset_refl (A \ H)) s.hK
  have e5 := edges_full hE
  have hlam := s.lam_ge
  have cR : ((H \ H₀).card : ℤ) = H.card - H₀.card := by
    rw [card_sdiff_of_subset hH₀, Nat.cast_sub cH₀]
  have e6 : ((H.card : ℤ) - H₀.card) * (κ + 1) ≤ edges E (H \ H₀) D := by
    rw [← cR, ← nsmul_eq_mul]; unfold edges; push_cast
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    have := s.hiR x (mem_sdiff.mp hx).1; omega
  have e5' : (edges E H₀ K : ℤ) = H₀.card * K.card := by exact_mod_cast e5
  rw [cN] at i1
  rw [cM] at i2
  have he := s.edges_eq
  have pr : (0 : ℤ) ≤ (H₀.card - k₁) * (K.card - k₂) := mul_nonneg (by omega) (by omega)
  have pr2 : (0 : ℤ) ≤ (H.card - H₀.card) * (κ + 2 - k₂) := mul_nonneg (by omega) (by omega)
  have hk' : (k₁ : ℤ) = κ + 2 - k₂ := by omega
  have esum : (edges E A D : ℤ) ≥ edges E H₀ K + edges E H₀ (D \ K) + edges E (A \ H) K + edges E (H \ H₀) D := by
    omega
  have hg : (0 : ℤ) ≤ g := by positivity
  unfold F2 at i1 i2
  rw [hk'] at i1 pr
  nlinarith

/-- a perfect matching of the complement, in both directions -/
structure PM (E : Rel) (A D : Finset ℕ) (f f' : ℕ → ℕ) : Prop where
  m : Mat E A D f
  m' : Mat (tr E) D A f'
  l : ∀ x ∈ A, f' (f x) = x
  r : ∀ y ∈ D, f (f' y) = y

theorem PM.flip (h : PM E A D f f') : PM (tr E) D A f' f := ⟨h.m', h.m, h.r, h.l⟩

theorem CE.exists_pm (h : CE κ g E A D) : ∃ f f', PM E A D f f' := by
  obtain ⟨f, hf⟩ := h.fi
  have hs : Set.SurjOn f A D := surjOn_of_injOn_of_card_le f hf.2.1 hf.1 h.eq.ge
  have hg : ∀ y ∈ D, Function.invFunOn f A y ∈ A ∧ f (Function.invFunOn f A y) = y := fun y hy =>
    ⟨Function.invFunOn_mem (hs hy), Function.invFunOn_eq (hs hy)⟩
  refine ⟨f, Function.invFunOn f A, hf, ⟨?_, fun y hy => (hg y hy).1, ?_⟩, ?_, fun y hy => (hg y hy).2⟩
  · intro y hy z hz hyz; rw [← (hg y hy).2, ← (hg z hz).2, hyz]
  · intro y hy
    have := hf.2.2 _ (hg y hy).1
    rw [(hg y hy).2] at this; exact this
  · intro x hx
    have := hg (f x) (hf.2.1 x hx)
    exact hf.1 this.1 hx this.2

/-- the rows in `H` with at most `q + a - 1` non-neighbours -/
noncomputable def Ha (E : Rel) (D H : Finset ℕ) (q a : ℕ) : Finset ℕ :=
  H.filter fun x => D.card + 1 ≤ dg E D x + q + a

/-- a class of weight more than `V` leaves large completely joined sets -/
theorem CE.heavy (h : CE κ g E A D) (hP : P ⊆ A) (hQ : Q ⊆ D) (hc : P.card = Q.card)
    (hE : ∀ x ∈ P, ∀ y ∈ Q, ¬ E x y)
    (hw : V κ g D.card < (edges E P D : ℤ) + edges E A Q - P.card * ((κ : ℤ) - 1)) :
    ∃ Z ⊆ A \ P, ∃ S ⊆ D \ Q, Z.Nonempty ∧ S.Nonempty ∧ D.card + 1 ≤ Z.card + S.card + P.card ∧
      ∀ z ∈ Z, ∀ s ∈ S, E z s := by
  have hno : ¬ Fi E (A \ P) (D \ Q) := fun hfi => by
    have := h.class_le hP hQ hc hE hfi; linarith
  obtain ⟨Z, hZ, S, hS, hZS, hj⟩ := BCGConjecture.hall hno
  have c1 := card_le_card hZ
  have c2 := card_le_card hS
  have c3 := card_le_card hP
  have c4 := card_le_card hQ
  rw [card_sdiff_of_subset hP] at c1
  rw [card_sdiff_of_subset hQ] at c2 hZS
  have := h.eq
  exact ⟨Z, hZ, S, hS, card_pos.mp (by omega), card_pos.mp (by omega), by omega, hj⟩

/-- properties of large completely joined sets `Z` and `S`, where `Z` is disjoint from `P` and has a low row -/
theorem Sp.blocked (s : Sp κ g p q vX vY E A D H K) (hpm : PM E A D f f') (hP : P ⊆ A) (hZ : Z ⊆ A \ P)
    (hS : S ⊆ D) (hS0 : S.Nonempty) (hc : D.card + 1 ≤ Z.card + S.card + P.card)
    (hE : ∀ z ∈ Z, ∀ s ∈ S, E z s) (hlow : ∃ z ∈ Z, z ∉ H) :
    S ⊆ Ha (tr E) A K p P.card ∧ (∃ y ∈ S, f' y ∈ P) ∧
      (∃ x₁ ∈ P, ∃ x₂ ∈ P, x₁ ≠ x₂ ∧ (∃ y ∈ S, ¬ E x₁ y) ∧ ∃ y ∈ S, ¬ E x₂ y) ∧
      ∀ x ∈ P, ∀ y ∈ S, ¬ E x y → dg E D x + 3 + g ≤ p + P.card := by
  classical
  obtain ⟨z, hz, hzH⟩ := hlow
  have hZA : Z ⊆ A := hZ.trans sdiff_subset
  have hzl : z ∈ A \ H := mem_sdiff.mpr ⟨hZA hz, hzH⟩
  have hSK : ∀ y ∈ S, y ∈ K := by
    intro y hy
    by_contra hn
    exact s.split z hzl y (mem_sdiff.mpr ⟨hS hy, hn⟩) (hE z hz y hy)
  have hSp : S.card ≤ p := by
    have h1 := s.lowR z hzl
    have h2 := dg_mono (E := E) hS z
    rw [dg_full (hE z hz)] at h2; omega
  have hn := s.ce.eq
  have hcol : ∀ y ∈ S, Z.card ≤ dg (tr E) A y := by
    intro y hy
    have h2 := dg_mono (E := tr E) hZA y
    rwa [dg_full (E := tr E) (fun z hz => hE z hz y hy)] at h2
  have cP := card_le_card hP
  have cAP : (A \ P).card = A.card - P.card := card_sdiff_of_subset hP
  have cZ := card_le_card hZ
  have cAPZ : ((A \ P) \ Z).card = (A \ P).card - Z.card := card_sdiff_of_subset hZ
  have hS1 := hS0.card_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    have := hcol y hy
    exact mem_filter.mpr ⟨hSK y hy, by omega⟩
  · by_contra hno
    push Not at hno
    have h1 : S.card ≤ ((A \ P) \ Z).card := by
      refine card_le_card_of_injOn f' (fun y hy => ?_) (hpm.m'.1.mono (by exact_mod_cast hS))
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hpm.m'.2.1 y (hS hy), hno y hy⟩, fun hz' => ?_⟩
      exact hpm.m'.2.2 y (hS hy) (hE _ hz' y hy)
    omega
  · have hfull : (A.filter fun x => ∀ y ∈ S, E x y).card + S.card < D.card :=
      s.ce.noJoin (filter_subset _ _) hS ⟨z, mem_filter.mpr ⟨hZA hz, hE z hz⟩⟩ hS0
        fun x hx y hy => (mem_filter.mp hx).2 y hy
    have h1 : A ⊆ (A.filter fun x => ∀ y ∈ S, E x y) ∪ ((A \ P) \ Z) ∪ (P.filter fun x => ∃ y ∈ S, ¬ E x y) := by
      intro x hx
      by_cases h2 : ∀ y ∈ S, E x y
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx, h2⟩))
      · push Not at h2
        by_cases h3 : x ∈ P
        · exact mem_union_right _ (mem_filter.mpr ⟨h3, h2⟩)
        · refine mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx, h3⟩, fun h4 => ?_⟩))
          obtain ⟨y, hy, h5⟩ := h2; exact h5 (hE x h4 y hy)
    have h2 := card_le_card h1
    have h3 := card_union_le ((A.filter fun x => ∀ y ∈ S, E x y) ∪ ((A \ P) \ Z)) (P.filter fun x => ∃ y ∈ S, ¬ E x y)
    have h4 := card_union_le (A.filter fun x => ∀ y ∈ S, E x y) ((A \ P) \ Z)
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := one_lt_card.mp (show 1 < (P.filter fun x => ∃ y ∈ S, ¬ E x y).card by omega)
    have h5 := mem_filter.mp hx₁
    have h6 := mem_filter.mp hx₂
    exact ⟨x₁, h5.1, x₂, h6.1, hne, h5.2, h6.2⟩
  · intro x hx y hy hxy
    have h1 := s.ce.wt_le (hP hx) (hS hy) hxy
    have h2 := hcol y hy
    unfold wt V at h1
    omega

/-- for `a ≤ κ + 3` with `a (κ + 1) > V` there is no class of `a` high rows and `a` low columns whose partners
are not in `Ha` -/
theorem Sp.pure (s : Sp κ g p q vX vY E A D H K) (hpm : PM E A D f f') {A₀ C : Finset ℕ}
    (hA₀ : A₀ ⊆ H) (hC : ∀ y ∈ C, y ∈ D \ K ∧ f' y ∉ Ha E D H q a) (cA : A₀.card = a) (cC : C.card = a)
    (ha1 : 1 ≤ a) (ha : a ≤ κ + 3) (haV : V κ g D.card < a * ((κ : ℤ) + 1))
    (hE : ∀ x ∈ A₀, ∀ y ∈ C, ¬ E x y) : False := by
  have hAA : A₀ ⊆ A := hA₀.trans s.hH
  have hCD : C ⊆ D := fun y hy => (mem_sdiff.mp (hC y hy).1).1
  have hlam := s.lam_ge
  have w1 : (a : ℤ) * (p + lam κ g + vY) ≤ edges E A₀ D := by
    rw [← cA, ← nsmul_eq_mul]; unfold edges; push_cast
    exact card_nsmul_le_sum _ _ _ fun x hx => s.hiR x (hA₀ hx)
  have w2 : (a : ℤ) * (q - vY) ≤ edges E A C := by
    rw [← cC, ← sum_tr, ← nsmul_eq_mul]; push_cast
    refine card_nsmul_le_sum _ _ _ fun y hy => ?_
    have := s.exC y (hC y hy).1; omega
  have hpq : (p : ℤ) = κ - 1 - q := by have := s.hpq; omega
  have ha0 : (0 : ℤ) ≤ a := by positivity
  have w3 : (a : ℤ) * (κ + 1) ≤ a * lam κ g := mul_le_mul_of_nonneg_left hlam ha0
  obtain ⟨Z, hZ, S, hS, hZ0, hS0, hZS, hj⟩ := s.ce.heavy hAA hCD (cA.trans cC.symm) hE (by
    rw [cA]; rw [hpq] at w1; nlinarith)
  have hSD : S ⊆ D := hS.trans sdiff_subset
  by_cases hlow : ∃ z ∈ Z, z ∉ H
  · obtain ⟨_, _, ⟨x₁, hx₁, _, _, _, ⟨y, hy, hxy⟩, _⟩, h4⟩ := s.blocked hpm hAA hZ hSD hS0 hZS hj hlow
    have h5 := h4 x₁ hx₁ y hy hxy
    have h6 := s.hiR x₁ (hA₀ hx₁)
    omega
  · push Not at hlow
    have h1 : Z ⊆ H \ A₀ := fun z hz => mem_sdiff.mpr ⟨hlow z hz, (mem_sdiff.mp (hZ hz)).2⟩
    have h2 := card_le_card h1
    rw [card_sdiff_of_subset hA₀] at h2
    have h3 := card_le_card hA₀
    have ht := s.t_ge
    have hlowC : ∃ y ∈ S, y ∉ K := by
      by_contra hno
      push Not at hno
      have := card_le_card (show S ⊆ K from hno)
      omega
    obtain ⟨h4, ⟨z, hz, hzC⟩, _⟩ := s.flip.blocked hpm.flip hCD hS (hZ.trans sdiff_subset) hZ0
      (by have := s.ce.eq; omega) (fun y hy z hz => hj z hz y hy) hlowC
    have h5 := (hC _ hzC).2
    rw [hpm.l z (mem_sdiff.mp (hZ hz)).1] at h5
    rw [cC] at h4
    exact h5 (h4 hz)

end BCGConjecture
