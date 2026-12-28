module

public import BCGConjecture.End

/-!
# Conjecture 1.2 of Brualdi, Cao and Goldwasser

An `n × n` matrix with entries 0 and 1 is a function `M : Fin n → Fin n → Bool`. The permutation matrix of `σ`
lies below it if `M i (σ i) = true` for all `i`; it contains the pattern `12⋯k` if there are rows
`p 0 < ⋯ < p (k-1)` with `σ (p 0) < ⋯ < σ (p (k-1))`.
-/

@[expose] public section

open Finset

namespace BCGConjecture

variable {n k : ℕ}

/-- number of zeros -/
def zeros (M : Fin n → Fin n → Bool) : ℕ := ((univ : Finset (Fin n × Fin n)).filter fun e => M e.1 e.2 = false).card

/-- `12⋯k`-permutation forcing, with nonzero permanent -/
def Forcing (k : ℕ) (M : Fin n → Fin n → Bool) : Prop :=
  (∃ σ : Equiv.Perm (Fin n), ∀ i, M i (σ i) = true) ∧
    ∀ σ : Equiv.Perm (Fin n), (∀ i, M i (σ i) = true) → ∃ p : Fin k → Fin n, StrictMono p ∧ StrictMono (σ ∘ p)

/-! ### The zero graph of a forcing matrix -/

/-- In a balanced colouring the partners can be chosen decreasing in every class. -/
theorem exists_antitone_perm (M : Fin n → Fin n → Bool) (σ : Equiv.Perm (Fin n)) (c : Fin n → ℕ)
    (hM : ∀ i j, c i = c j → M i (σ j) = true) :
    ∃ τ : Equiv.Perm (Fin n), (∀ i, M i (τ i) = true) ∧ ∀ i j, c i = c j → i < j → τ j < τ i := by
  classical
  -- rows and columns of the class `r`
  let R : ℕ → Finset (Fin n) := fun r => univ.filter fun i => c i = r
  let C : ℕ → Finset (Fin n) := fun r => (R r).image σ
  have hcard : ∀ r, (C r).card = (R r).card := fun r => card_image_of_injective _ σ.injective
  have hR : ∀ i, i ∈ R (c i) := fun i => mem_filter.mpr ⟨mem_univ _, rfl⟩
  -- the `i`-th smallest row goes to the `i`-th largest column
  let t : ∀ r, Fin (R r).card → Fin n := fun r x => (C r).orderEmbOfFin (hcard r) x.rev
  let τ : Fin n → Fin n := fun i => t (c i) (((R (c i)).orderIsoOfFin rfl).symm ⟨i, hR i⟩)
  have ht : ∀ r x, t r x ∈ C r := fun r x => orderEmbOfFin_mem _ _ _
  have hanti : ∀ i j, c i = c j → i < j → τ j < τ i := by
    intro i j hij hlt
    have key : ∀ r (hi : i ∈ R r) (hj : j ∈ R r),
        t r (((R r).orderIsoOfFin rfl).symm ⟨j, hj⟩) < t r (((R r).orderIsoOfFin rfl).symm ⟨i, hi⟩) := by
      intro r hi hj
      refine ((C r).orderEmbOfFin (hcard r)).strictMono (Fin.rev_lt_rev.mpr ?_)
      exact ((R r).orderIsoOfFin rfl).symm.strictMono (by exact hlt)
    have h1 := key (c i) (hR i) (by rw [hij]; exact hR j)
    have h2 : ∀ r (hj : j ∈ R r), r = c j → t r (((R r).orderIsoOfFin rfl).symm ⟨j, hj⟩) = τ j := by
      rintro r hj rfl; rfl
    rw [h2 (c i) _ hij] at h1
    exact h1
  have hcol : ∀ i, ∃ j, c j = c i ∧ σ j = τ i := by
    intro i
    obtain ⟨j, hj, hji⟩ := mem_image.mp (ht (c i) (((R (c i)).orderIsoOfFin rfl).symm ⟨i, hR i⟩))
    exact ⟨j, (mem_filter.mp hj).2, hji⟩
  have hinj : Function.Injective τ := by
    intro i j hij
    obtain ⟨i', h1, h2⟩ := hcol i
    obtain ⟨j', h3, h4⟩ := hcol j
    have h5 : i' = j' := σ.injective (by rw [h2, h4, hij])
    have h6 : c i = c j := by rw [← h1, ← h3, h5]
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hanti i j h6 h).ne'
    · exact h
    · exact absurd hij (hanti j i h6.symm h).ne
  refine ⟨Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hinj), fun i => ?_, hanti⟩
  obtain ⟨j, h1, h2⟩ := hcol i
  have := hM i j h1.symm
  rw [h2] at this
  exact this

/-- the zero graph of a matrix -/
def zeroGraph (M : Fin n → Fin n → Bool) : Rel :=
  fun x y => ∃ (hx : x < n) (hy : y < n), M ⟨x, hx⟩ ⟨y, hy⟩ = false

theorem zeroGraph_iff (M : Fin n → Fin n → Bool) (i j : Fin n) : zeroGraph M i j ↔ M i j = false :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨i.2, j.2, h⟩⟩

theorem edges_zeroGraph (M : Fin n → Fin n → Bool) : edges (zeroGraph M) (range n) (range n) = zeros M := by
  classical
  have h1 : zeros M = ∑ i : Fin n, (univ.filter fun j => M i j = false).card := by
    unfold zeros
    simp only [card_filter, ← univ_product_univ, sum_product]
  rw [h1, edges, sum_range fun x => dg (zeroGraph M) (range n) x]
  refine sum_congr rfl fun i _ => ?_
  unfold dg
  refine (card_bij (fun (j : Fin n) _ => (j : ℕ)) ?_ ?_ ?_).symm
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr j.2, (zeroGraph_iff M i j).mpr (mem_filter.mp hj).2⟩
  · intro j _ j' _ h; exact Fin.ext h
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    have h3 := mem_range.mp h1
    exact ⟨⟨y, h3⟩, mem_filter.mpr ⟨mem_univ _, (zeroGraph_iff M i ⟨y, h3⟩).mp h2⟩, rfl⟩

/-- The zero graph of a forcing matrix has a covering, but none with fewer than `k` classes. -/
theorem Forcing.le_B {M : Fin n → Fin n → Bool} (h : Forcing k M) :
    Fi (zeroGraph M) (range n) (range n) ∧ k ≤ B (zeroGraph M) (range n) (range n) := by
  classical
  obtain ⟨⟨σ₀, hσ₀⟩, hF⟩ := h
  have hfi : Fi (zeroGraph M) (range n) (range n) := by
    refine ⟨fun x => if hx : x < n then (σ₀ ⟨x, hx⟩ : ℕ) else 0, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      have hx' := mem_range.mp (mem_coe.mp hx)
      have hy' := mem_range.mp (mem_coe.mp hy)
      simp only [hx', hy', dite_eq_left] at hxy
      simpa using σ₀.injective (Fin.ext hxy)
    · intro x hx
      have hx' := mem_range.mp hx
      simp only [hx', dite_eq_left]; exact mem_range.mpr (σ₀ ⟨x, hx'⟩).2
    · intro x hx
      have hx' := mem_range.mp hx
      simp only [hx', dite_eq_left]
      intro hE
      have h1 := (zeroGraph_iff M ⟨x, hx'⟩ (σ₀ ⟨x, hx'⟩)).mp hE
      rw [hσ₀] at h1; exact absurd h1 (by simp)
  refine ⟨hfi, ?_⟩
  obtain ⟨f, c, h1, h2, h3, h4⟩ := hfi.covB
  have hfn : ∀ i : Fin n, f i < n := fun i => mem_range.mp (h2 i (mem_range.mpr i.2))
  have hinj : Function.Injective fun i : Fin n => (⟨f i, hfn i⟩ : Fin n) := by
    intro i j hij
    have : f i = f j := by simpa using hij
    exact Fin.ext (h1 (mem_coe.mpr (mem_range.mpr i.2)) (mem_coe.mpr (mem_range.mpr j.2)) this)
  obtain ⟨τ, hτ, hanti⟩ := exists_antitone_perm M
    (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)) (fun i => c i)
    (by
      intro i j hij
      have h5 := h4 i (mem_range.mpr i.2) j (mem_range.mpr j.2) hij
      by_contra hne
      exact h5 ((zeroGraph_iff M i ⟨f j, hfn j⟩).mpr (by simpa using hne)))
  obtain ⟨p, hp, hτp⟩ := hF τ hτ
  -- at most one element of the increasing sequence in every class
  have h5 : Set.InjOn (fun a : Fin k => c (p a)) (univ : Finset (Fin k)) := by
    intro a _ b _ hab
    rcases lt_trichotomy a b with h | h | h
    · exact absurd (hτp h) (not_lt.mpr (hanti _ _ hab (hp h)).le)
    · exact h
    · exact absurd (hτp h) (not_lt.mpr (hanti _ _ hab.symm (hp h)).le)
  have h6 := card_le_card_of_injOn (t := range (B (zeroGraph M) (range n) (range n))) _
    (fun a _ => mem_coe.mpr (mem_range.mpr (h3 _ (mem_range.mpr (p a).2)))) h5
  simpa using h6

/-- the lower bound of Conjecture 1.2 -/
theorem lower_bound {M : Fin n → Fin n → Bool} (h : Forcing k M) :
    (n : ℤ) * (k - 2) - (k : ℤ) * (k - 3) / 2 ≤ zeros M := by
  obtain ⟨hfi, hB⟩ := h.le_B
  have h1 := oneside _ _ _ k le_rfl hfi hB
  rw [edges_zeroGraph, card_range] at h1
  unfold F2 at h1
  have h2 : 2 * ((n : ℤ) * (k - 2)) - (k : ℤ) * (k - 3) ≤ 2 * zeros M := by
    linarith [show 2 * ((k : ℤ) - 1) * n - (k - 1) * (k - 2) - 2 * n + 2
      = 2 * ((n : ℤ) * (k - 2)) - (k : ℤ) * (k - 3) by ring]
  omega

/-! ### The bound is attained -/

/-- zeros of the matrix `B_{n,k}` of Brualdi, Cao and Goldwasser, with `r = k - 2`, except that the triangular
`r × r` block is upper triangular here and lower triangular in their article -/
def BZ (n r x y : ℕ) : Prop := (x < r ∧ (y < x ∨ r ≤ y)) ∨ (x = r ∧ y + 1 = n)

instance (n r x y : ℕ) : Decidable (BZ n r x y) := by unfold BZ; infer_instance

/-- the matrix with these zeros -/
def BM (n r : ℕ) (i j : Fin n) : Bool := !decide (BZ n r i j)

theorem BM_true {r : ℕ} {i j : Fin n} : BM n r i j = true ↔ ¬ BZ n r i j := by simp [BM]
theorem BM_false {r : ℕ} {i j : Fin n} : BM n r i j = false ↔ BZ n r i j := by simp [BM]

theorem BM_fix {r : ℕ} (σ : Equiv.Perm (Fin n)) (h : ∀ i, BM n r i (σ i) = true) :
    ∀ d, ∀ i : Fin n, (i : ℕ) < r → r ≤ i + d → σ i = i := by
  intro d
  induction d with
  | zero => intro i h1 h2; omega
  | succ d ih =>
    intro i h1 h2
    have h3 := BM_true.mp (h i)
    unfold BZ at h3
    by_contra hne
    have h4 : (σ i : ℕ) ≠ i := fun h => hne (Fin.ext h)
    have h5 := ih (σ i) (by omega) (by omega)
    exact hne (σ.injective h5)

theorem BM_forcing {r : ℕ} (hn : r + 2 ≤ n) : Forcing (r + 2) (BM n r) := by
  refine ⟨⟨Equiv.refl _, fun i => BM_true.mpr ?_⟩, fun σ hσ => ?_⟩
  · unfold BZ; simp only [Equiv.refl_apply]; omega
  have hfix : ∀ i : Fin n, (i : ℕ) < r → σ i = i := fun i hi => BM_fix σ hσ r i hi (by omega)
  have hge : ∀ i : Fin n, r ≤ (i : ℕ) → r ≤ (σ i : ℕ) := by
    intro i hi
    by_contra hlt
    have := σ.injective (hfix (σ i) (by omega))
    rw [this] at hlt; omega
  obtain ⟨x, hx⟩ := σ.surjective ⟨n - 1, by omega⟩
  have hx' : (σ x : ℕ) = n - 1 := by rw [hx]
  have hxr : r < (x : ℕ) := by
    have h1 := BM_true.mp (hσ x)
    unfold BZ at h1
    by_contra hle
    omega
  have h1 := hge ⟨r, by omega⟩ le_rfl
  have h2 : (σ ⟨r, by omega⟩ : ℕ) < n - 1 := by
    have h3 : (σ ⟨r, by omega⟩ : ℕ) ≠ n - 1 := by
      intro h4
      have := σ.injective (Fin.ext (h4.trans hx'.symm))
      rw [← this] at hxr
      exact lt_irrefl _ hxr
    have := (σ ⟨r, by omega⟩).2
    omega
  let p : Fin (r + 2) → Fin n := fun a => if h : (a : ℕ) ≤ r then ⟨a, by omega⟩ else x
  have p1 : ∀ a : Fin (r + 2), ∀ h : (a : ℕ) ≤ r, p a = ⟨a, by omega⟩ := fun a h => by simp [p, h]
  have p2 : ∀ a : Fin (r + 2), ¬ (a : ℕ) ≤ r → p a = x := fun a h => by simp [p, h]
  refine ⟨p, fun a b hab => ?_, fun a b hab => ?_⟩
  · have hab' : (a : ℕ) < b := hab
    have hb := b.2
    rw [p1 a (by omega), Fin.lt_def]
    by_cases h : (b : ℕ) ≤ r
    · rw [p1 b h]; exact hab'
    · rw [p2 b h]; change (a : ℕ) < x; omega
  · have hab' : (a : ℕ) < b := hab
    have hb := b.2
    simp only [Function.comp_apply]
    rw [p1 a (by omega), Fin.lt_def]
    by_cases h : (b : ℕ) ≤ r
    · rw [p1 b h, hfix ⟨a, by omega⟩ (by change (a : ℕ) < r; omega)]
      by_cases h3 : (b : ℕ) < r
      · rw [hfix ⟨b, by omega⟩ h3]; exact hab'
      · have := hge ⟨b, by omega⟩ (by change r ≤ (b : ℕ); omega)
        change (a : ℕ) < _; omega
    · rw [p2 b h, hx']
      by_cases h3 : (a : ℕ) < r
      · rw [hfix ⟨a, by omega⟩ h3]; change (a : ℕ) < _; omega
      · have : (⟨a, by omega⟩ : Fin n) = ⟨r, by omega⟩ := Fin.ext (by change (a : ℕ) = r; omega)
        rw [this]; exact h2

theorem BM_zeros {r : ℕ} (hn : r + 2 ≤ n) : 2 * zeros (BM n r) + r * r + r = 2 * (n * r) + 2 := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = r + (m + 2) := ⟨n - r - 2, by omega⟩
  have hG : ∀ x ∈ range (r + (m + 2)), ∀ y ∈ range (r + (m + 2)),
      (zeroGraph (BM (r + (m + 2)) r) x y ↔ BZ (r + (m + 2)) r x y) := fun x hx y hy =>
    (zeroGraph_iff (BM (r + (m + 2)) r) ⟨x, mem_range.mp hx⟩ ⟨y, mem_range.mp hy⟩).trans BM_false
  have hdg : ∀ x ∈ range (r + (m + 2)), dg (zeroGraph (BM (r + (m + 2)) r)) (range (r + (m + 2))) x
      = ((range (r + (m + 2))).filter (BZ (r + (m + 2)) r x)).card := by
    intro x hx
    unfold dg
    congr 1
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1, (hG x hx y h.1).mp h.2⟩, fun h => ⟨h.1, (hG x hx y h.1).mpr h.2⟩⟩
  rw [← edges_zeroGraph, edges, sum_congr rfl hdg, sum_range_add]
  have h1 : ∀ x ∈ range r, ((range (r + (m + 2))).filter (BZ (r + (m + 2)) r x)).card = x + (m + 2) := by
    intro x hx
    have hx := mem_range.mp hx
    have : (range (r + (m + 2))).filter (BZ (r + (m + 2)) r x) = range x ∪ Ico r (r + (m + 2)) := by
      ext y; simp only [mem_filter, mem_range, mem_union, mem_Ico, BZ]; omega
    rw [this, card_union_of_disjoint, card_range, Nat.card_Ico]
    · omega
    · rw [disjoint_left]; intro y hy hy'
      have := mem_range.mp hy; have := mem_Ico.mp hy'; omega
  have h2 : ∑ x ∈ range (m + 2), ((range (r + (m + 2))).filter (BZ (r + (m + 2)) r (r + x))).card = 1 := by
    rw [sum_eq_single 0]
    · have : (range (r + (m + 2))).filter (BZ (r + (m + 2)) r (r + 0)) = {r + m + 1} := by
        ext y; simp only [mem_filter, mem_range, mem_singleton, BZ]; omega
      rw [this, card_singleton]
    · intro x _ hx
      rw [card_eq_zero, filter_eq_empty_iff]
      intro y _; unfold BZ; omega
    · intro h; exact absurd (mem_range.mpr (by omega)) h
  rw [sum_congr rfl h1, h2, sum_add_distrib, sum_const, card_range, smul_eq_mul]
  have h3 := sum_range_id_mul_two r
  have h4 : r * (r - 1) + r = r * r := by
    rcases r with _ | r
    · rfl
    · rw [Nat.add_sub_cancel]; ring
  have h5 : (r + (m + 2)) * r = r * r + r * (m + 2) := by ring
  rw [h5]; omega

/-- **Conjecture 1.2 of Brualdi, Cao and Goldwasser.** For `2 ≤ k ≤ n` every `n × n` matrix with entries 0 and 1 and
nonzero permanent that is `12⋯k`-permutation forcing has at least `n(k-2) - k(k-3)/2` zeros, and there is such a
matrix with exactly this number of zeros. -/
theorem conjecture_1_2_aux (n k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) :
    (∀ M : Fin n → Fin n → Bool, Forcing k M → (n : ℤ) * (k - 2) - (k : ℤ) * (k - 3) / 2 ≤ zeros M) ∧
      ∃ M : Fin n → Fin n → Bool, Forcing k M ∧ (zeros M : ℤ) = (n : ℤ) * (k - 2) - (k : ℤ) * (k - 3) / 2 := by
  refine ⟨fun M h => lower_bound h, ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
  refine ⟨BM n r, BM_forcing hn, ?_⟩
  have h1 : (2 * zeros (BM n r) + r * r + r : ℤ) = 2 * (n * r) + 2 := by exact_mod_cast BM_zeros hn
  have h2 : ((r + 2 : ℕ) : ℤ) * (((r + 2 : ℕ) : ℤ) - 3) = r * r + r - 2 := by push_cast; ring
  have h3 : (n : ℤ) * (((r + 2 : ℕ) : ℤ) - 2) = n * r := by push_cast; ring
  rw [h2, h3]
  omega

end BCGConjecture
