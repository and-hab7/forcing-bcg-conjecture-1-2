module

public import Mathlib

/-!
# Coverings of the rows of a bipartite graph by balanced independent classes

Rows and columns are finite sets of natural numbers, a graph is a relation `E x y` (row `x`, column `y`).
A class consists of equally many rows and columns with no edge between them.
`Cov E A D k`: the rows `A` are covered by at most `k` pairwise disjoint classes with columns in `D`.
-/

@[expose] public section

open Finset

namespace BCGConjecture

abbrev Rel := ℕ → ℕ → Prop

/-- the transposed graph -/
def tr (E : Rel) : Rel := fun a b => E b a

@[simp] theorem tr_apply (E : Rel) (a b : ℕ) : tr E a b ↔ E b a := Iff.rfl
@[simp] theorem tr_tr (E : Rel) : tr (tr E) = E := rfl

open scoped Classical in
/-- number of neighbours of `x` in `S` -/
noncomputable def dg (E : Rel) (S : Finset ℕ) (x : ℕ) : ℕ := (S.filter (E x)).card

/-- number of edges between `A` and `D` -/
noncomputable def edges (E : Rel) (A D : Finset ℕ) : ℕ := ∑ x ∈ A, dg E D x

/-- `f` matches `A` into `D` in the complement of `E` -/
def Mat (E : Rel) (A D : Finset ℕ) (f : ℕ → ℕ) : Prop :=
  Set.InjOn f A ∧ (∀ i ∈ A, f i ∈ D) ∧ ∀ i ∈ A, ¬ E i (f i)

/-- `f` and the colouring `c` describe a covering of `A` by `k` classes with columns in `D` -/
def CovBy (E : Rel) (A D : Finset ℕ) (k : ℕ) (f c : ℕ → ℕ) : Prop :=
  Set.InjOn f A ∧ (∀ i ∈ A, f i ∈ D) ∧ (∀ i ∈ A, c i < k) ∧ ∀ i ∈ A, ∀ j ∈ A, c i = c j → ¬ E i (f j)

def Cov (E : Rel) (A D : Finset ℕ) (k : ℕ) : Prop := ∃ f c, CovBy E A D k f c

/-- there is a covering -/
def Fi (E : Rel) (A D : Finset ℕ) : Prop := ∃ f, Mat E A D f

/-- least number of classes (`0` if there is no covering) -/
noncomputable def B (E : Rel) (A D : Finset ℕ) : ℕ := sInf {l | Cov E A D l}

variable {E : Rel} {A A' A₁ A₂ D D' D₁ D₂ P Q Z S : Finset ℕ} {k l k₁ k₂ : ℕ} {f c : ℕ → ℕ}

/-! ### degrees and edges -/

theorem dg_mono (h : D' ⊆ D) (x : ℕ) : dg E D' x ≤ dg E D x := by
  classical
  unfold dg; exact card_le_card (filter_subset_filter _ h)

theorem dg_rel_mono {E' : Rel} {x : ℕ} (h : ∀ y ∈ S, E' x y → E x y) : dg E' S x ≤ dg E S x := by
  classical
  unfold dg
  exact card_le_card fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, h y (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩

theorem dg_rel_lt {E' : Rel} {x y : ℕ} (h : ∀ y ∈ S, E' x y → E x y) (hy : y ∈ S) (h1 : E x y) (h2 : ¬ E' x y) :
    dg E' S x < dg E S x := by
  classical
  unfold dg
  refine card_lt_card ⟨fun y hy => mem_filter.mpr ⟨(mem_filter.mp hy).1, h y (mem_filter.mp hy).1 (mem_filter.mp hy).2⟩,
    fun hc => h2 (mem_filter.mp (hc (mem_filter.mpr ⟨hy, h1⟩))).2⟩

theorem dg_union (h : Disjoint D₁ D₂) (x : ℕ) : dg E (D₁ ∪ D₂) x = dg E D₁ x + dg E D₂ x := by
  classical
  unfold dg; rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

theorem dg_sdiff (h : Q ⊆ D) (x : ℕ) : dg E (D \ Q) x + dg E Q x = dg E D x := by
  rw [← dg_union (E := E) sdiff_disjoint, sdiff_union_of_subset h]

theorem dg_le_card (S : Finset ℕ) (x : ℕ) : dg E S x ≤ S.card := by
  classical
  unfold dg; exact card_filter_le _ _

theorem dg_full {x : ℕ} (h : ∀ y ∈ S, E x y) : dg E S x = S.card := by
  classical
  unfold dg; rw [filter_true_of_mem h]

theorem dg_zero {x : ℕ} (h : ∀ y ∈ S, ¬ E x y) : dg E S x = 0 := by
  classical
  unfold dg; rw [filter_false_of_mem h, card_empty]

theorem dg_empty (x : ℕ) : dg E ∅ x = 0 := dg_zero (by simp)

theorem dg_eq_zero {x : ℕ} (h : dg E S x = 0) : ∀ y ∈ S, ¬ E x y := by
  classical
  unfold dg at h; intro y hy hE
  have := card_eq_zero.mp h
  exact absurd (this ▸ mem_filter.mpr ⟨hy, hE⟩ : y ∈ (∅ : Finset ℕ)) (by simp)

theorem dg_eq_card {x : ℕ} (h : S.card ≤ dg E S x) : ∀ y ∈ S, E x y := by
  classical
  unfold dg at h; intro y hy
  have := eq_of_subset_of_card_le (filter_subset (E x) S) h
  rw [← this] at hy; exact (mem_filter.mp hy).2

theorem dg_pos {x y : ℕ} (hy : y ∈ S) (h : E x y) : 1 ≤ dg E S x := by
  classical
  unfold dg; exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, h⟩⟩

theorem dg_singleton_le (x y : ℕ) : dg E {y} x ≤ 1 := (dg_le_card _ _).trans (by simp)

theorem edges_tr (E : Rel) (A D : Finset ℕ) : edges (tr E) D A = edges E A D := by
  classical
  unfold edges dg
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := D) E
  simp only [bipartiteAbove, bipartiteBelow] at this
  rw [this]; rfl

theorem edges_union_left (h : Disjoint A₁ A₂) : edges E (A₁ ∪ A₂) D = edges E A₁ D + edges E A₂ D := by
  unfold edges; exact sum_union h

theorem edges_union_right (h : Disjoint D₁ D₂) : edges E A (D₁ ∪ D₂) = edges E A D₁ + edges E A D₂ := by
  unfold edges; rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => dg_union h x

theorem edges_split_left (h : P ⊆ A) : edges E A D = edges E (A \ P) D + edges E P D := by
  rw [← edges_union_left sdiff_disjoint, sdiff_union_of_subset h]

theorem edges_split_right (h : Q ⊆ D) : edges E A D = edges E A (D \ Q) + edges E A Q := by
  rw [← edges_union_right sdiff_disjoint, sdiff_union_of_subset h]

theorem edges_mono (hA : A' ⊆ A) (hD : D' ⊆ D) : edges E A' D' ≤ edges E A D := by
  rw [edges_split_left hA, edges_split_right (A := A') hD]; omega

theorem edges_full (h : ∀ z ∈ Z, ∀ s ∈ S, E z s) : edges E Z S = Z.card * S.card := by
  unfold edges; rw [sum_congr rfl fun z hz => dg_full (h z hz)]; simp

theorem edges_none (h : ∀ z ∈ P, ∀ s ∈ Q, ¬ E z s) : edges E P Q = 0 := by
  unfold edges; exact sum_eq_zero fun z hz => dg_zero (h z hz)

/-- deleting the rows `P` and the columns `Q` -/
theorem edges_delete (hP : P ⊆ A) (hQ : Q ⊆ D) :
    edges E A D + edges E P Q = edges E (A \ P) (D \ Q) + edges E P D + edges E A Q := by
  have h1 := edges_split_left (E := E) (D := D) hP
  have h2 := edges_split_right (E := E) (A := A \ P) hQ
  have h3 := edges_split_left (E := E) (D := Q) hP
  omega

theorem sum_tr (E : Rel) (A Q : Finset ℕ) : ∑ y ∈ Q, dg (tr E) A y = edges E A Q := edges_tr E A Q

/-! ### coverings -/

theorem CovBy.mat (h : CovBy E A D k f c) : Mat E A D f := ⟨h.1, h.2.1, fun i hi => h.2.2.2 i hi i hi rfl⟩

theorem Cov.fi (h : Cov E A D k) : Fi E A D := by obtain ⟨f, c, h⟩ := h; exact ⟨f, h.mat⟩

theorem Mat.mono (h : Mat E A D f) (hA : A' ⊆ A) (hD : ∀ i ∈ A', f i ∈ D') : Mat E A' D' f :=
  ⟨h.1.mono (by exact_mod_cast hA), hD, fun i hi => h.2.2 i (hA hi)⟩

theorem CovBy.mono (h : CovBy E A D k f c) (hA : A' ⊆ A) (hD : ∀ i ∈ A', f i ∈ D') : CovBy E A' D' k f c :=
  ⟨h.1.mono (by exact_mod_cast hA), hD, fun i hi => h.2.2.1 i (hA hi),
    fun i hi j hj => h.2.2.2 i (hA hi) j (hA hj)⟩

theorem Cov.mono (h : Cov E A D k) (hA : A' ⊆ A) (hD : D ⊆ D') (hk : k ≤ l) : Cov E A' D' l := by
  obtain ⟨f, c, h⟩ := h
  exact ⟨f, c, h.1.mono (by exact_mod_cast hA), fun i hi => hD (h.2.1 i (hA hi)),
    fun i hi => (h.2.2.1 i (hA hi)).trans_le hk, fun i hi j hj => h.2.2.2 i (hA hi) j (hA hj)⟩

theorem Fi.mono (h : Fi E A D) (hA : A' ⊆ A) (hD : D ⊆ D') : Fi E A' D' := by
  obtain ⟨f, h⟩ := h; exact ⟨f, h.mono hA fun i hi => hD (h.2.1 i (hA hi))⟩

theorem Fi.cov (h : Fi E A D) : Cov E A D A.card := by
  obtain ⟨f, h⟩ := h
  refine ⟨f, fun i => if hi : i ∈ A then (A.equivFin ⟨i, hi⟩ : ℕ) else 0, h.1, h.2.1, ?_, ?_⟩
  · intro i hi; simp [hi]
  · intro i hi j hj hij
    simp only [hi, hj, dite_eq_left] at hij
    have : (⟨i, hi⟩ : A) = ⟨j, hj⟩ := A.equivFin.injective (Fin.ext hij)
    have : i = j := by simpa using this
    subst this; exact h.2.2 i hi

theorem B_le (h : Cov E A D l) : B E A D ≤ l := Nat.sInf_le h

theorem Fi.covB (h : Fi E A D) : Cov E A D (B E A D) := Nat.sInf_mem (s := {l | Cov E A D l}) ⟨_, h.cov⟩

theorem Fi.B_le_card (h : Fi E A D) : B E A D ≤ A.card := B_le h.cov

theorem Fi.B_le_iff (h : Fi E A D) : B E A D ≤ l ↔ Cov E A D l :=
  ⟨fun hl => h.covB.mono subset_rfl subset_rfl hl, B_le⟩

theorem Mat.card_le (h : Mat E A D f) : A.card ≤ D.card := card_le_card_of_injOn f h.2.1 h.1

theorem Cov.union (h₁ : Cov E A₁ D₁ k₁) (h₂ : Cov E A₂ D₂ k₂) (hD : Disjoint D₁ D₂) :
    Cov E (A₁ ∪ A₂) (D₁ ∪ D₂) (k₁ + k₂) := by
  obtain ⟨f, c, a1, a2, a3, a4⟩ := h₁
  obtain ⟨g, d, b1, b2, b3, b4⟩ := h₂
  have key : ∀ i ∈ A₁, ∀ j ∈ A₂, f i ≠ g j := fun i hi j hj h =>
    (Finset.disjoint_left.mp hD) (a2 i hi) (h ▸ b2 j hj)
  have m2 : ∀ i ∈ A₁ ∪ A₂, i ∉ A₁ → i ∈ A₂ := fun i hi h => (Finset.mem_union.mp hi).resolve_left h
  refine ⟨fun i => if i ∈ A₁ then f i else g i, fun i => if i ∈ A₁ then c i else k₁ + d i, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj h
    have hi' := Finset.mem_coe.mp hi
    have hj' := Finset.mem_coe.mp hj
    by_cases h1 : i ∈ A₁ <;> by_cases h2 : j ∈ A₁ <;> simp only [h1, h2, ite_true, ite_false] at h
    · exact a1 h1 h2 h
    · exact absurd h (key i h1 j (m2 j hj' h2))
    · exact absurd h.symm (key j h2 i (m2 i hi' h1))
    · exact b1 (m2 i hi' h1) (m2 j hj' h2) h
  · intro i hi
    by_cases h1 : i ∈ A₁
    · simp [h1, a2 i h1]
    · simp [h1, b2 i (m2 i hi h1)]
  · intro i hi
    by_cases h1 : i ∈ A₁
    · have := a3 i h1; simp only [h1, ite_true]; omega
    · have := b3 i (m2 i hi h1); simp only [h1, ite_false]; omega
  · intro i hi j hj h
    by_cases h1 : i ∈ A₁ <;> by_cases h2 : j ∈ A₁ <;> simp only [h1, h2, ite_true, ite_false] at h ⊢
    · exact a4 i h1 j h2 h
    · have := a3 i h1; omega
    · have := a3 j h2; omega
    · exact b4 i (m2 i hi h1) j (m2 j hj h2) (by omega)

theorem exists_inj (h : P.card ≤ Q.card) : ∃ f : ℕ → ℕ, Set.InjOn f P ∧ ∀ i ∈ P, f i ∈ Q := by
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq h
  obtain ⟨e⟩ : Nonempty (P ≃ T) := ⟨Finset.equivOfCardEq hc.symm⟩
  refine ⟨fun i => if hi : i ∈ P then e ⟨i, hi⟩ else 0, ?_, ?_⟩
  · intro i hi j hj h
    have hi' := mem_coe.mp hi
    have hj' := mem_coe.mp hj
    simp only [hi', hj', dite_eq_left] at h
    simpa using e.injective (Subtype.ext h)
  · intro i hi; simp only [hi, dite_eq_left]; exact hT (e ⟨i, hi⟩).2

/-- one class -/
theorem Cov.single (h : P.card ≤ Q.card) (hE : ∀ x ∈ P, ∀ y ∈ Q, ¬ E x y) : Cov E P Q 1 := by
  obtain ⟨f, h1, h2⟩ := exists_inj h
  exact ⟨f, fun _ => 0, h1, h2, fun _ _ => Nat.one_pos, fun i hi j hj _ => hE i hi _ (h2 j hj)⟩

/-- adding one class -/
theorem Cov.addClass (h : Cov E (A \ P) (D \ Q) l) (hP : P ⊆ A) (hQ : Q ⊆ D) (hc : P.card ≤ Q.card)
    (hE : ∀ x ∈ P, ∀ y ∈ Q, ¬ E x y) : Cov E A D (l + 1) := by
  have := h.union (Cov.single hc hE) sdiff_disjoint
  rwa [sdiff_union_of_subset hP, sdiff_union_of_subset hQ] at this

theorem Cov.flip (h : Cov E A D k) (hc : D.card ≤ A.card) : Cov (tr E) D A k := by
  obtain ⟨f, c, h1, h2, h3, h4⟩ := h
  have hs : Set.SurjOn f A D := surjOn_of_injOn_of_card_le f h2 h1 hc
  have hg : ∀ y ∈ D, Function.invFunOn f A y ∈ A ∧ f (Function.invFunOn f A y) = y := fun y hy =>
    ⟨Function.invFunOn_mem (hs hy), Function.invFunOn_eq (hs hy)⟩
  refine ⟨Function.invFunOn f A, fun y => c (Function.invFunOn f A y), ?_, fun y hy => (hg y hy).1,
    fun y hy => h3 _ (hg y hy).1, ?_⟩
  · intro y hy z hz h
    rw [← (hg y hy).2, ← (hg z hz).2, h]
  · intro y hy z hz h
    have := h4 _ (hg z hz).1 _ (hg y hy).1 h.symm
    rw [(hg y hy).2] at this; exact this

theorem Fi.flip (h : Fi E A D) (hc : D.card ≤ A.card) : Fi (tr E) D A := (h.cov.flip hc).fi

/-- shrink the set of columns to the used ones -/
theorem Cov.tight (h : Cov E A D k) : ∃ D' ⊆ D, D'.card = A.card ∧ Cov E A D' k := by
  obtain ⟨f, c, h⟩ := h
  refine ⟨A.image f, ?_, card_image_of_injOn h.1, f, c, h.mono subset_rfl fun i hi => mem_image_of_mem f hi⟩
  intro y hy; obtain ⟨i, hi, rfl⟩ := mem_image.mp hy; exact h.2.1 i hi

/-- a row and a column that are not adjacent and have degree sum less than `k` can be added to one of the classes -/
theorem Cov.insertPair {x y : ℕ} (h : Cov E A D k) (hx : x ∉ A) (hy : y ∉ D) (hE : ¬ E x y)
    (hd : dg E D x + dg (tr E) A y < k) : Cov E (insert x A) (insert y D) k := by
  classical
  obtain ⟨f, c, h1, h2, h3, h4⟩ := h
  -- colours hit by `x` or by `y`
  let T₁ := (A.filter fun i => E x (f i)).image c
  let T₂ := (A.filter fun i => E i y).image c
  have c1 : T₁.card ≤ dg E D x := by
    refine card_image_le.trans ?_
    unfold dg
    refine card_le_card_of_injOn f (fun i hi => ?_) (h1.mono fun i hi => mem_coe.mpr (mem_filter.mp (mem_coe.mp hi)).1)
    have hi := mem_filter.mp hi
    exact mem_filter.mpr ⟨h2 i hi.1, hi.2⟩
  have c2 : T₂.card ≤ dg (tr E) A y := card_image_le
  obtain ⟨j, hj, hjT⟩ : ∃ j ∈ range k, j ∉ T₁ ∪ T₂ := by
    by_contra hc
    push Not at hc
    have := card_le_card (show range k ⊆ T₁ ∪ T₂ from hc)
    have := card_union_le T₁ T₂
    rw [card_range] at *; omega
  have hne : ∀ i ∈ A, i ≠ x := fun i hi h => hx (h ▸ hi)
  have hj1 : ∀ i ∈ A, c i = j → ¬ E x (f i) := fun i hi hc he =>
    hjT (mem_union_left _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩, hc⟩))
  have hj2 : ∀ i ∈ A, c i = j → ¬ E i y := fun i hi hc he =>
    hjT (mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩, hc⟩))
  refine ⟨Function.update f x y, Function.update c x j, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · rw [Function.update_self, Function.update_of_ne (hne b hb)] at hab
      exact absurd (hab ▸ h2 b hb) hy
    · rw [Function.update_self, Function.update_of_ne (hne a ha)] at hab
      exact absurd (hab ▸ h2 a ha) hy
    · rw [Function.update_of_ne (hne a ha), Function.update_of_ne (hne b hb)] at hab
      exact h1 ha hb hab
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · rw [Function.update_self]; exact mem_insert_self _ _
    · rw [Function.update_of_ne (hne a ha)]; exact mem_insert_of_mem (h2 a ha)
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · rw [Function.update_self]; exact mem_range.mp hj
    · rw [Function.update_of_ne (hne a ha)]; exact h3 a ha
  · intro a ha b hb
    rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
    · subst ha'; subst hb'; intro _; rw [Function.update_self]; exact hE
    · subst ha'
      rw [Function.update_self, Function.update_of_ne (hne b hb'), Function.update_of_ne (hne b hb')]
      exact fun h => hj1 b hb' h.symm
    · subst hb'
      rw [Function.update_self, Function.update_self, Function.update_of_ne (hne a ha')]
      exact fun h => hj2 a ha' h
    · rw [Function.update_of_ne (hne a ha'), Function.update_of_ne (hne b hb'), Function.update_of_ne (hne b hb')]
      exact h4 a ha' b hb'

/-- Hall's theorem: without a covering there are large completely joined sets. -/
theorem hall (h : ¬ Fi E A D) :
    ∃ Z ⊆ A, ∃ S ⊆ D, D.card + 1 ≤ Z.card + S.card ∧ ∀ z ∈ Z, ∀ s ∈ S, E z s := by
  classical
  by_contra hc
  push Not at hc
  have hall := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i : A => D.filter fun y => ¬ E i y)).mp ?_
  · obtain ⟨f, hf, hm⟩ := hall
    refine h ⟨fun i => if hi : i ∈ A then f ⟨i, hi⟩ else 0, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      have hi' := Finset.mem_coe.mp hi
      have hj' := Finset.mem_coe.mp hj
      simp only [hi', hj', dite_eq_left] at hij
      simpa using hf hij
    · intro i hi
      simp only [hi, dite_eq_left]
      exact (Finset.mem_filter.mp (hm ⟨i, hi⟩)).1
    · intro i hi
      simp only [hi, dite_eq_left]
      exact (Finset.mem_filter.mp (hm ⟨i, hi⟩)).2
  · intro T
    by_contra hT
    push Not at hT
    obtain ⟨z, hz, s, hs, hzs⟩ := hc (T.map (Function.Embedding.subtype _)) (by
        intro x hx; obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx; exact y.2)
      (D \ T.biUnion fun i => D.filter fun y => ¬ E i y) Finset.sdiff_subset (by
        have h1 : (T.biUnion fun i => D.filter fun y => ¬ E i y) ⊆ D := by
          intro y hy; simp only [Finset.mem_biUnion, Finset.mem_filter] at hy; obtain ⟨_, _, h, _⟩ := hy; exact h
        rw [Finset.card_map, Finset.card_sdiff_of_subset h1]
        have := Finset.card_le_card h1
        omega)
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hz
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and, not_not] at hs
    exact hzs (hs.2 z' hz' hs.1)

/-- easy direction: joined sets are small -/
theorem Mat.joined_le (h : Mat E A D f) (hZ : Z ⊆ A) (hS : S ⊆ D) (hE : ∀ z ∈ Z, ∀ s ∈ S, E z s) :
    Z.card + S.card ≤ D.card := by
  have h1 : Z.image f ⊆ D \ S := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    exact mem_sdiff.mpr ⟨h.2.1 z (hZ hz), fun hs => h.2.2 z (hZ hz) (hE z hz _ hs)⟩
  have h2 := card_le_card h1
  rw [card_image_of_injOn (h.1.mono (by exact_mod_cast hZ)), card_sdiff_of_subset hS] at h2
  have := card_le_card hS
  omega

/-- twice the bound `F(m,n,k) = (k-1)n - (k-1)(k-2)/2 - m + 1` -/
def F2 (m n k : ℤ) : ℤ := 2 * (k - 1) * n - (k - 1) * (k - 2) - 2 * m + 2

end BCGConjecture
