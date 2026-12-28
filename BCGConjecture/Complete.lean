module

public import BCGConjecture.Cover
public import BCGConjecture.Count

/-!
# Covering the high rows by low columns
-/

@[expose] public section

open Finset

namespace BCGConjecture

variable {E : Rel} {A D H K P Q Z S T A₁ C H₀ Y : Finset ℕ} {κ g p q vX vY a l r : ℕ} {x y : ℕ} {f f' : ℕ → ℕ}

/-! ### vertices whose partner lies outside a given set -/

theorem PM.card_filter (hpm : PM E A D f f') (hQ : Q ⊆ D) (T : Finset ℕ) :
    Q.card ≤ (Q.filter fun y => f' y ∉ T).card + T.card := by
  have h1 : (Q.filter fun y => ¬ f' y ∉ T).card ≤ T.card := by
    refine card_le_card_of_injOn f' (fun y hy => ?_) (hpm.m'.1.mono fun y hy => ?_)
    · have := (mem_filter.mp hy).2; push Not at this; exact this
    · exact hQ (mem_filter.mp (mem_coe.mp hy)).1
  have h2 := card_filter_add_card_filter_not (s := Q) (fun y => f' y ∉ T)
  omega

/-- upper bound for the number of high rows with few non-neighbours -/
theorem Sp.Ha_card (s : Sp κ g p q vX vY E A D H K) (a : ℕ) :
    ((Ha E D H q a).card : ℤ) * (((D \ K).card : ℤ) + 1 - q - a) ≤ q * (D \ K).card := by
  have h1 : ((Ha E D H q a).card : ℤ) * (((D \ K).card : ℤ) + 1 - q - a) ≤ edges E (Ha E D H q a) (D \ K) := by
    rw [← nsmul_eq_mul]; unfold edges; push_cast
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    have h2 := (mem_filter.mp hx).2
    have h3 := dg_sdiff (E := E) s.hK x
    have h4 := dg_le_card (E := E) K x
    have h5 := s.cN
    omega
  have h2 := edges_mono (E := E) (show Ha E D H q a ⊆ H from filter_subset _ _) (subset_refl (D \ K))
  have h3 := s.eY_le
  have h4 := s.eY_eq
  have h5 := s.cN
  rw [← h5] at h3
  omega

/-! ### the class formed by a high row, low rows and high columns -/

theorem Sp.star (s : Sp κ g p q vX vY E A D H K) (hpm : PM E A D f f') (hx : x ∈ H) (hA₁ : A₁ ⊆ A \ H)
    (hC : C ⊆ K) (cA : A₁.card + 1 = a) (cC : C.card = a) (hxC : ∀ y ∈ C, ¬ E x y)
    (hE : ∀ i ∈ A₁, ∀ y ∈ C, ¬ E i y)
    (hw : V κ g D.card < (dg E D x : ℤ) - p + a * lam κ g + vX) :
    ((a = 2 ∨ ∀ i ∈ A₁, i ∉ (Ha (tr E) A K p a).image f') ∧ dg E D x + 3 + g ≤ p + a) ∨
      (¬ (a = 2 ∨ ∀ i ∈ A₁, i ∉ (Ha (tr E) A K p a).image f')) ∨
      ((∃ y ∈ C, dg (tr E) A y + 3 + g ≤ q + a) ∧ ∃ y ∈ C, f' y ∈ Ha E D H q a) := by
  classical
  have hxA : x ∈ A := s.hH hx
  have hxA₁ : x ∉ A₁ := fun h => (mem_sdiff.mp (hA₁ h)).2 hx
  have hPA : insert x A₁ ⊆ A := insert_subset hxA (hA₁.trans sdiff_subset)
  have hCD : C ⊆ D := hC.trans s.hK
  have cP : (insert x A₁).card = a := by rw [card_insert_of_notMem hxA₁, cA]
  have hPC : ∀ i ∈ insert x A₁, ∀ y ∈ C, ¬ E i y := by
    intro i hi y hy
    rcases mem_insert.mp hi with rfl | hi
    · exact hxC y hy
    · exact hE i hi y hy
  have cA' : (A₁.card : ℤ) = a - 1 := by omega
  have w1 : ((a : ℤ) - 1) * (p - vX) ≤ ∑ i ∈ A₁, (dg E D i : ℤ) := by
    rw [← cA', ← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun i hi => ?_
    have := s.exR i (hA₁ hi); omega
  have w2 : (edges E (insert x A₁) D : ℤ) = dg E D x + ∑ i ∈ A₁, (dg E D i : ℤ) := by
    unfold edges; rw [sum_insert hxA₁]; push_cast; rfl
  have w3 : (a : ℤ) * (q + lam κ g + vX) ≤ edges E A C := by
    rw [← cC, ← sum_tr, ← nsmul_eq_mul]; push_cast
    exact card_nsmul_le_sum _ _ _ fun y hy => s.hiC y (hC hy)
  have hκ : (κ : ℤ) = p + q + 1 := by have := s.hpq; omega
  obtain ⟨Z, hZ, S, hS, hZ0, hS0, hZS, hj⟩ := s.ce.heavy hPA hCD (cP.trans cC.symm) hPC (by
    rw [cP, w2]
    have e1 : ((κ : ℤ) - 1) = p + q := by omega
    rw [e1]
    have e2 : ((a : ℤ) - 1) * (p - vX) + a * (q + lam κ g + vX) - a * (p + q) = - p + a * lam κ g + vX := by ring
    linarith)
  have hSD : S ⊆ D := hS.trans sdiff_subset
  by_cases hlow : ∃ z ∈ Z, z ∉ H
  · obtain ⟨h1, ⟨y, hy, hyP⟩, ⟨x₁, hx₁, x₂, hx₂, hne, ⟨y₁, hy₁, hxy₁⟩, ⟨y₂, hy₂, hxy₂⟩⟩, h4⟩ :=
      s.blocked hpm hPA hZ hSD hS0 hZS hj hlow
    rw [cP] at h1 h4
    by_cases hc : a = 2 ∨ ∀ i ∈ A₁, i ∉ (Ha (tr E) A K p a).image f'
    · refine Or.inl ⟨hc, ?_⟩
      by_cases hx' : ∀ i ∈ A₁, i ∉ (Ha (tr E) A K p a).image f'
      · have h5 : f' y = x := by
          rcases mem_insert.mp hyP with h | h
          · exact h
          · exact absurd (mem_image_of_mem f' (h1 hy)) (hx' _ h)
        have h6 := hpm.m'.2.2 y (hSD hy)
        rw [h5] at h6
        exact h4 x (mem_insert_self _ _) y hy h6
      · have ha2 : a = 2 := hc.resolve_right hx'
        have : x₁ = x ∨ x₂ = x := by
          by_contra hno
          push Not at hno
          have h5 := (mem_insert.mp hx₁).resolve_left hno.1
          have h6 := (mem_insert.mp hx₂).resolve_left hno.2
          have := one_lt_card.mpr ⟨x₁, h5, x₂, h6, hne⟩
          omega
        rcases this with rfl | rfl
        · exact h4 _ (mem_insert_self _ _) y₁ hy₁ hxy₁
        · exact h4 _ (mem_insert_self _ _) y₂ hy₂ hxy₂
    · exact Or.inr (Or.inl hc)
  · push Not at hlow
    have h1 : Z ⊆ H \ {x} := fun z hz => mem_sdiff.mpr ⟨hlow z hz, fun h =>
      (mem_sdiff.mp (hZ hz)).2 (mem_insert.mpr (Or.inl (mem_singleton.mp h)))⟩
    have h2 := card_le_card h1
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hx), card_singleton] at h2
    have hh : 1 ≤ H.card := card_pos.mpr ⟨x, hx⟩
    have ht := s.t_ge
    have h3 := card_le_card hC
    have hlowC : ∃ y ∈ S, y ∉ K := by
      by_contra hno
      push Not at hno
      have := card_le_card (show S ⊆ K \ C from fun y hy => mem_sdiff.mpr ⟨hno y hy, (mem_sdiff.mp (hS hy)).2⟩)
      rw [card_sdiff_of_subset hC] at this
      omega
    obtain ⟨h4, ⟨z, hz, hzC⟩, _, h6⟩ := s.flip.blocked hpm.flip hCD hS (hZ.trans sdiff_subset) hZ0
      (by have := s.ce.eq; omega) (fun y hy z hz => hj z hz y hy) hlowC
    rw [cC] at h4 h6
    have hzA := (mem_sdiff.mp (hZ hz)).1
    refine Or.inr (Or.inr ⟨⟨f z, hzC, ?_⟩, f z, hzC, ?_⟩)
    · exact h6 (f z) hzC z hz (hpm.m.2.2 z hzA)
    · rw [hpm.l z hzA]; exact h4 hz

/-- upper bound for the number of rows in a set `X` of low rows, if no `a - 1` of them have `a` common
non-neighbours in `Q` -/
theorem Sp.complete_count (s : Sp κ g p q vX vY E A D H K) (hQ : Q ⊆ K) (a : ℕ) (X : Finset ℕ) (hX : X ⊆ A \ H)
    (ha : 2 ≤ a)
    (hno : ∀ A₁ ⊆ X, ∀ C ⊆ Q, A₁.card + 1 = a → C.card = a → ¬ ∀ i ∈ A₁, ∀ y ∈ C, ¬ E i y) :
    X.card * (Q.card - p).choose a ≤ (a - 2) * Q.card.choose a := by
  classical
  refine double_count E X Q (Q.card - p) a (a - 2) ?_ ?_
  · intro i hi
    refine ⟨Q.filter fun y => ¬ E i y, filter_subset _ _, ?_, fun y hy => (mem_filter.mp hy).2⟩
    have h1 := card_filter_add_card_filter_not (s := Q) (E i)
    have h2 := s.lowR i (hX hi)
    have h3 := dg_mono (E := E) (hQ.trans s.hK) i
    have h4 : (Q.filter (E i)).card = dg E Q i := by unfold dg; congr
    omega
  · intro C hC cC X' hX' hE
    by_contra hlt
    obtain ⟨A₁, hA₁, cA⟩ := exists_subset_card_eq (show a - 1 ≤ X'.card by omega)
    exact hno A₁ (hA₁.trans hX') C hC (by omega) cC fun i hi y hy => hE i (hA₁ hi) y hy

section arith

variable {n b z α dx N M vX' lm h₁ : ℤ} {q p a l κ g : ℤ}

theorem Nbig (hq : 1 ≤ q) (hp : 0 ≤ p) (hκ : κ = p + q + 1) (ha : κ + 4 ≤ a)
    (hz : (a - 1) * (κ + 1) ≤ z + q) (hzb : z ≤ b) (hb : 2 * (q + 1) * b ≤ 2 * κ * N - κ * (κ + 1)) :
    2 * (q + 1) * (a - 1) + κ + 1 ≤ 2 * N := by
  have h1 : 2 * (q + 1) * ((a - 1) * (κ + 1) - q) ≤ 2 * (q + 1) * b :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h2 : 0 ≤ 2 * (q + 1) * (a - 1 - q) := mul_nonneg (by linarith) (by linarith)
  have h3 : κ * (2 * (q + 1) * (a - 1) + κ + 1) ≤ κ * (2 * N) := by
    linarith [show 2 * (q + 1) * ((a - 1) * (κ + 1) - q) + κ * (κ + 1) - 2 * (q + 1) * (a - 1 - q)
      = κ * (2 * (q + 1) * (a - 1) + κ + 1) by ring]
  exact le_of_mul_le_mul_left h3 (by linarith)

theorem Nbig_e (hq : 1 ≤ q) (hp : 0 ≤ p) (hκ : κ = p + q + 1) (ha : κ + 4 ≤ a) (hl : l ≤ 2 * q + 3)
    (hN : 2 * (q + 1) * (a - 1) + κ + 1 ≤ 2 * N) (h : N - l + 1 + 3 ≤ p + a) : False := by
  have h1 : 1 * (κ + 3) ≤ q * (a - 1) := mul_le_mul hq (by linarith) (by linarith) (by linarith)
  have h2 : q * 4 ≤ q * (a - 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith

theorem Nbig_H (hq : 1 ≤ q) (hp : 0 ≤ p) (hκ : κ = p + q + 1) (ha : κ + 4 ≤ a)
    (hN : 2 * (q + 1) * (a - 1) + κ + 1 ≤ 2 * N) (hH : h₁ * (N + 1 - q - a) ≤ q * N) : h₁ ≤ q + 1 := by
  by_contra hc
  have hc' : q + 2 ≤ h₁ := by omega
  have h0 : q * (q + 3) ≤ q * (a - 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h1 : 0 ≤ N + 1 - q - a := by nlinarith
  have h2 : (q + 2) * (N + 1 - q - a) ≤ h₁ * (N + 1 - q - a) := mul_le_mul_of_nonneg_right hc' h1
  nlinarith

theorem exists_least {ρ L v : ℤ} (hL : 1 ≤ L) (h : L + v ≤ ρ) :
    ∃ a : ℕ, 2 ≤ a ∧ ρ < a * L + v ∧ ((a : ℤ) - 1) * L + v ≤ ρ := by
  have hex : ∃ a : ℕ, ρ < a * L + v := by
    refine ⟨(ρ - v).toNat + 1, ?_⟩
    have h0 : ρ - v ≤ ((ρ - v).toNat : ℤ) := Int.self_le_toNat _
    have h1 : (((ρ - v).toNat + 1 : ℕ) : ℤ) * 1 ≤ (((ρ - v).toNat + 1 : ℕ) : ℤ) * L :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    push_cast at h1 ⊢
    linarith
  have hsp := Nat.find_spec hex
  have h2 : 2 ≤ Nat.find hex := by
    by_contra hlt
    have : Nat.find hex = 0 ∨ Nat.find hex = 1 := by omega
    rcases this with h0 | h0
    · rw [h0] at hsp; push_cast at hsp; linarith
    · rw [h0] at hsp; push_cast at hsp; linarith
  refine ⟨Nat.find hex, h2, hsp, ?_⟩
  have h1 := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  push Not at h1
  rwa [Nat.cast_sub (by omega), Nat.cast_one] at h1

end arith

/-- a high row with few non-neighbours among the low columns is adjacent to all high columns -/
theorem Sp.complete (s : Sp κ g p q vX vY E A D H K) (hpm : PM E A D f f') (hq : 1 ≤ q) (hx : x ∈ H)
    (hl : l ≤ 2 * q + 3) (hα : (D \ K).card + 1 ≤ dg E (D \ K) x + l) : ∀ y ∈ K, E x y := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨y₀, hy₀, hxy₀⟩ := hno
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = K.filter fun y => ¬ E x y := ⟨_, rfl⟩
  have hQK : Q ⊆ K := by rw [hQd]; exact filter_subset _ _
  have hxQ : ∀ y ∈ Q, ¬ E x y := fun y hy => by rw [hQd] at hy; exact (mem_filter.mp hy).2
  have cQ : dg E K x + Q.card = K.card := by
    rw [hQd, ← card_filter_add_card_filter_not (s := K) (E x)]; unfold dg; congr
  have hdx := dg_sdiff (E := E) s.hK x
  have hdxA := s.hiR x hx
  have cN := s.cN
  have cM := s.cM
  have ht := s.t_ge
  have hlam := s.lam_ge
  have hκ : (κ : ℤ) = p + q + 1 := by have := s.hpq; omega
  -- `V - deg x + p ≤ ρ`
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℤ, ρ = (Q.card : ℤ) + l - q - 3 - g := ⟨_, rfl⟩
  have hVρ : V κ g D.card - dg E D x + p ≤ ρ := by unfold V; omega
  have hyρ : lam κ g + vX ≤ ρ := by
    have h1 := s.ce.wt_le (s.hH hx) (s.hK hy₀) hxy₀
    have h2 := s.hiC y₀ hy₀
    unfold wt at h1
    omega
  obtain ⟨a, ha2, haρ, hmin⟩ := exists_least (by linarith) hyρ
  have hz : ((a : ℤ) - 1) * (κ + 1) ≤ Q.card + q := by
    have h3 : ((a : ℤ) - 1) * (κ + 1) ≤ (a - 1) * lam κ g := mul_le_mul_of_nonneg_left hlam (by omega)
    omega
  have hstar : ∀ A₁ ⊆ A \ H, ∀ C ⊆ Q, A₁.card + 1 = a → C.card = a → (∀ i ∈ A₁, ∀ y ∈ C, ¬ E i y) → _ :=
    fun A₁ hA₁ C hC cA cC hE => s.star hpm hx hA₁ (hC.trans hQK) cA cC (fun y hy => hxQ y (hC hy)) hE
      (by linarith)
  have hyC : ∀ C ⊆ Q, ∀ y ∈ C, (q : ℤ) + lam κ g + vX ≤ dg (tr E) A y := fun C hC y hy => s.hiC y (hQK (hC hy))
  rcases Nat.lt_or_ge a 3 with ha3 | ha3
  · -- `a = 2`
    obtain rfl : a = 2 := by omega
    obtain ⟨i, hi⟩ := s.neR
    have h1 := card_filter_add_card_filter_not (s := Q) (E i)
    have h2 := s.lowR i hi
    have h3 := dg_mono (E := E) (hQK.trans s.hK) i
    have h4 : (Q.filter (E i)).card = dg E Q i := by unfold dg; congr
    push_cast at hz
    obtain ⟨C, hC, cC⟩ := exists_subset_card_eq (show 2 ≤ (Q.filter fun y => ¬ E i y).card by omega)
    have hCQ : C ⊆ Q := hC.trans (filter_subset _ _)
    rcases hstar {i} (singleton_subset_iff.mpr hi) C hCQ (by simp) cC (by
        intro j hj y hy; rw [mem_singleton.mp hj]; exact (mem_filter.mp (hC hy)).2) with ⟨_, h5⟩ | h5 | ⟨⟨y, hy, h5⟩, _⟩
    · omega
    · exact h5 (Or.inl rfl)
    · have := hyC C hCQ y hy; omega
  · -- `a ≥ 3`
    obtain ⟨X₁, hX₁⟩ : ∃ X₁, X₁ = (A \ H).filter fun i => f i ∉ Ha (tr E) A K p a := ⟨_, rfl⟩
    have hX₁A : X₁ ⊆ A \ H := by rw [hX₁]; exact filter_subset _ _
    have cX₁ : (A \ H).card ≤ X₁.card + (Ha (tr E) A K p a).card := by
      rw [hX₁]; exact hpm.flip.card_filter sdiff_subset _
    have hX₁i : ∀ A₁ ⊆ X₁, ∀ i ∈ A₁, i ∉ (Ha (tr E) A K p a).image f' := by
      intro A₁ hA₁ i hi hc
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
      have h1 := hA₁ hi
      rw [hX₁] at h1
      have h2 := (mem_filter.mp h1).2
      rw [hpm.r y (s.hK (mem_filter.mp hy).1)] at h2
      exact h2 hy
    have hKa := s.flip.Ha_card a
    have h2t : (Q.card : ℤ) ≤ K.card := by exact_mod_cast card_le_card hQK
    have hM0 : 2 * ((A \ H).card : ℤ) ≥ 2 * Q.card + κ + 1 := by omega
    have hap : ((a : ℤ) - 2) * 1 ≤ (a - 2) * q := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hz' : ((a : ℤ) - 1) * (p + 3) ≤ Q.card + 1 := by
      rw [hκ] at hz
      linarith [show ((a : ℤ) - 1) * (p + q + 1 + 1) = (a - 1) * (p + 3) + (a - 2) * q + q - (a - 2) * 1 - 1 by ring]
    have hMa : (2 * (a : ℤ) - 1) * (p + 3) ≤ 2 * (A \ H).card + 2 := by
      linarith [show (2 * (a : ℤ) - 1) * (p + 3) = 2 * ((a - 1) * (p + 3)) + p + 3 by ring]
    have hMr : (2 * (a : ℝ) - 1) * (p + 3) ≤ 2 * ((A \ H).card : ℕ) + 2 := by exact_mod_cast hMa
    have hKr : ((Ha (tr E) A K p a).card : ℝ) * (((A \ H).card : ℕ) + 1 - p - a) ≤ p * ((A \ H).card : ℕ) := by
      exact_mod_cast hKa
    rcases Nat.lt_or_ge a (κ + 4) with ha4 | ha4
    · have h1 := s.complete_count hQK a X₁ hX₁A ha2 (by
        intro A₁ hA₁ C hC cA cC hE
        rcases hstar A₁ (hA₁.trans hX₁A) C hC cA cC hE with ⟨_, h5⟩ | h5 | ⟨⟨y, hy, h5⟩, _⟩
        · omega
        · exact h5 (Or.inr (hX₁i A₁ hA₁))
        · have := hyC C hC y hy; omega)
      refine low_count ha3 ?_ ?_ hMr hKr cX₁ h1
      · have : ((a : ℤ) - 1) * (p + 3) ≤ Q.card + 3 := by linarith
        exact_mod_cast this
      · rintro rfl; push_cast at hz'; omega
    · -- `a ≥ κ + 4`
      have ha4' : (κ : ℤ) + 4 ≤ a := by exact_mod_cast ha4
      have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
      have hb := s.b_le
      rw [← cN] at hb
      have hN := Nbig hq' (by positivity) hκ ha4' hz h2t hb
      have hHa := Nbig_H hq' (by positivity) hκ ha4' hN (s.Ha_card a)
      obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁, Q₁ = Q.filter fun y => f' y ∉ Ha E D H q a := ⟨_, rfl⟩
      have hQ₁Q : Q₁ ⊆ Q := by rw [hQ₁]; exact filter_subset _ _
      have cQ₁ : Q.card ≤ Q₁.card + (Ha E D H q a).card := by
        rw [hQ₁]; exact hpm.card_filter (hQK.trans s.hK) _
      have h1 := s.complete_count (hQ₁Q.trans hQK) a X₁ hX₁A ha2 (by
        intro A₁ hA₁ C hC cA cC hE
        rcases hstar A₁ (hA₁.trans hX₁A) C (hC.trans hQ₁Q) cA cC hE with ⟨_, h5⟩ | h5 | ⟨_, y, hy, h5⟩
        · have h6 : (l : ℤ) ≤ 2 * q + 3 := by exact_mod_cast hl
          exact Nbig_e hq' (by positivity) hκ ha4' h6 hN (by omega)
        · exact h5 (Or.inr (hX₁i A₁ hA₁))
        · have h6 := hC hy
          rw [hQ₁] at h6
          exact (mem_filter.mp h6).2 h5)
      refine low_count ha3 ?_ (by omega) hMr hKr cX₁ h1
      have h7 : ((a : ℤ) - 3) * 1 ≤ (a - 3) * q := mul_le_mul_of_nonneg_left hq' (by omega)
      have : ((a : ℤ) - 1) * (p + 3) ≤ Q₁.card + 3 := by
        rw [hκ] at hz
        have h8 : (Q.card : ℤ) ≤ Q₁.card + q + 1 := by omega
        linarith [show ((a : ℤ) - 1) * (p + q + 1 + 1) = (a - 1) * (p + 3) + (a - 3) * q + 2 * q - (a - 3) * 1 - 2 by ring]
      exact_mod_cast this

/-- the high rows can be covered by classes with low columns -/
theorem Sp.coverable (s : Sp κ g p q vX vY E A D H K) (hpm : PM E A D f f') : Fi E H (D \ K) := by
  by_contra hno
  obtain ⟨Z, hZ, S, hS, hZS, hj⟩ := BCGConjecture.hall hno
  have cN := s.cN
  have ht := s.t_ge
  have c1 := card_le_card hZ
  have c2 := card_le_card hS
  obtain ⟨y, hy⟩ : S.Nonempty := card_pos.mp (by omega)
  have hZ0 : Z.Nonempty := card_pos.mp (by omega)
  have hZq : Z.card ≤ q := by
    have h1 := s.lowC y (hS hy)
    have h2 := dg_mono (E := tr E) (hZ.trans s.hH) y
    rw [dg_full (E := tr E) (fun z hz => hj z hz y hy)] at h2
    omega
  have h1 := hZ0.card_pos
  have hd : Disjoint S K := by
    rw [disjoint_left]; intro i hi hi'; exact (mem_sdiff.mp (hS hi)).2 hi'
  have h2 := s.ce.noJoin (hZ.trans s.hH) (union_subset (hS.trans sdiff_subset) s.hK) hZ0
    ⟨y, mem_union_left _ hy⟩ (by
      intro z hz y hy
      rcases mem_union.mp hy with hy | hy
      · exact hj z hz y hy
      · refine s.complete hpm (by omega) (hZ hz) (l := Z.card) (by omega) ?_ y hy
        have h3 := dg_mono (E := E) hS z
        rw [dg_full (hj z hz)] at h3
        omega)
  rw [card_union_of_disjoint hd] at h2
  have := card_le_card s.hK
  omega

theorem Sp.qzero (s : Sp κ g p q vX vY E A D H K) (hq : q = 0) : Cov E H (D \ K) 1 := by
  have cN := s.cN
  have ht := s.t_ge
  refine Cov.single (by omega) fun x hx y hy hE => ?_
  have h1 := s.lowC y hy
  have h2 := dg_pos (E := tr E) (s.hH hx) (show tr E y x from hE)
  omega

/-- a row with few neighbours can be added to one of the classes, after changing the partners of some rows -/
theorem Cov.rearrange (h : Cov E (H₀.erase x) Y r) (hx : x ∈ H₀) (hq : ∀ y ∈ Y, dg (tr E) H₀ y < r)
    (hα : dg E Y x + H₀.card ≤ Y.card) : Cov E H₀ Y r := by
  classical
  obtain ⟨f, c, h1, h2, h3, h4⟩ := h
  obtain ⟨A', hA'⟩ : ∃ A', A' = H₀.erase x := ⟨_, rfl⟩
  rw [← hA'] at h1 h2 h3 h4
  have hxA' : x ∉ A' := by rw [hA']; exact notMem_erase _ _
  have hins : insert x A' = H₀ := by rw [hA']; exact insert_erase hx
  have cA' : A'.card + 1 = H₀.card := by rw [← hins, card_insert_of_notMem hxA']
  have hA'H : A' ⊆ H₀ := by rw [hA']; exact erase_subset _ _
  have himg : A'.image f ⊆ Y := fun y hy => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hy; exact h2 i hi
  obtain ⟨U, hU⟩ : ∃ U, U = (Y \ A'.image f).filter fun y => ¬ E x y := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℕ → Finset ℕ, R = fun j => A'.filter fun i => c i = j ∧ E x (f i) := ⟨_, rfl⟩
  have cU : 1 + ∑ j ∈ range r, (R j).card ≤ U.card := by
    have e1 : ∑ j ∈ range r, (R j).card = dg E (A'.image f) x := by
      have e2 : (A'.filter fun i => E x (f i)).card = ∑ j ∈ range r, (R j).card := by
        rw [card_eq_sum_card_fiberwise (f := c) (t := range r)
          (fun i hi => mem_coe.mpr (mem_range.mpr (h3 i (mem_filter.mp (mem_coe.mp hi)).1)))]
        refine sum_congr rfl fun j _ => ?_
        rw [hR, filter_filter]; congr 1; ext i; simp only [mem_filter]; tauto
      rw [← e2]; unfold dg
      rw [filter_image, card_image_of_injOn (h1.mono fun i hi => mem_coe.mpr (mem_filter.mp (mem_coe.mp hi)).1)]
    have e3 := dg_sdiff (E := E) himg x
    have e4 := card_filter_add_card_filter_not (s := Y \ A'.image f) (E x)
    have e5 : ((Y \ A'.image f).filter (E x)).card = dg E (Y \ A'.image f) x := by unfold dg; congr
    rw [card_sdiff_of_subset himg, card_image_of_injOn h1] at e4
    rw [← hU] at e4
    rw [e1]; omega
  -- a class without neighbours of `y`
  have hcl : ∀ y ∈ U, ∃ j < r, ∀ i ∈ A', c i = j → ¬ E i y := by
    intro y hy
    have hyY : y ∈ Y := by rw [hU] at hy; exact (mem_sdiff.mp (mem_filter.mp hy).1).1
    by_contra hno
    push Not at hno
    have h5 : range r ⊆ (A'.filter fun i => E i y).image c := by
      intro j hj
      obtain ⟨i, hi, hc, hE⟩ := hno j (mem_range.mp hj)
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, hE⟩, hc⟩
    have h6 := (card_le_card h5).trans card_image_le
    have h7 : (A'.filter fun i => E i y).card = dg (tr E) A' y := by unfold dg; congr
    have h8 := dg_mono (E := tr E) hA'H y
    have h9 := hq y hyY
    rw [card_range] at h6; omega
  choose! J hJ1 hJ2 using hcl
  obtain ⟨j, hj, hjc⟩ : ∃ j ∈ range r, (R j).card + 1 ≤ (U.filter fun y => J y = j).card := by
    by_contra hno
    push Not at hno
    have h5 : U.card = ∑ j ∈ range r, (U.filter fun y => J y = j).card :=
      card_eq_sum_card_fiberwise fun y hy => mem_coe.mpr (mem_range.mpr (hJ1 y (mem_coe.mp hy)))
    have h6 : ∑ j ∈ range r, (U.filter fun y => J y = j).card ≤ ∑ j ∈ range r, (R j).card :=
      sum_le_sum fun j hj => by have := hno j hj; omega
    omega
  obtain ⟨P, hP⟩ : ∃ P, P = insert x (R j) := ⟨_, rfl⟩
  have hRA : R j ⊆ A' := by rw [hR]; exact filter_subset _ _
  obtain ⟨e, he1, he2⟩ := exists_inj (P := P) (Q := U.filter fun y => J y = j) (by
    rw [hP, card_insert_of_notMem fun h => hxA' (hRA h)]; exact hjc)
  have heU : ∀ i ∈ P, e i ∈ Y ∧ e i ∉ A'.image f ∧ ¬ E x (e i) ∧ ∀ i' ∈ A', c i' = j → ¬ E i' (e i) := by
    intro i hi
    have h5 := mem_filter.mp (he2 i hi)
    have h6 := h5.1
    rw [hU] at h6
    have h7 := mem_filter.mp h6
    have h8 := mem_sdiff.mp h7.1
    exact ⟨h8.1, h8.2, h7.2, fun i' hi' hc => hJ2 _ h5.1 i' hi' (hc.trans h5.2.symm)⟩
  have hmem : ∀ i ∈ H₀, i ∉ P → i ∈ A' ∧ i ≠ x := by
    intro i hi hiP
    rw [← hins] at hi
    have hne : i ≠ x := fun h => hiP (by rw [hP, h]; exact mem_insert_self _ _)
    exact ⟨(mem_insert.mp hi).resolve_left hne, hne⟩
  have hcol : ∀ i ∈ P, (if i = x then j else c i) = j := by
    intro i hi
    split_ifs with h
    · rfl
    · rw [hP] at hi
      have := (mem_insert.mp hi).resolve_left h
      rw [hR] at this
      exact (mem_filter.mp this).2.1
  refine ⟨fun i => if i ∈ P then e i else f i, fun i => if i = x then j else c i, ?_, ?_, ?_, ?_⟩
  · intro i hi i' hi' hii
    have hi := mem_coe.mp hi
    have hi' := mem_coe.mp hi'
    by_cases h5 : i ∈ P <;> by_cases h6 : i' ∈ P <;> simp only [h5, h6, ite_true, ite_false] at hii
    · exact he1 h5 h6 hii
    · exact absurd (hii ▸ mem_image_of_mem f (hmem i' hi' h6).1) (heU i h5).2.1
    · exact absurd (hii.symm ▸ mem_image_of_mem f (hmem i hi h5).1) (heU i' h6).2.1
    · exact h1 (hmem i hi h5).1 (hmem i' hi' h6).1 hii
  · intro i hi
    by_cases h5 : i ∈ P
    · simp only [h5, ite_true]; exact (heU i h5).1
    · simp only [h5, ite_false]; exact h2 i (hmem i hi h5).1
  · intro i hi
    by_cases h5 : i = x
    · simp only [h5, ite_true]; exact mem_range.mp hj
    · simp only [h5, ite_false]
      rw [← hins] at hi
      exact h3 i ((mem_insert.mp hi).resolve_left h5)
  · intro i hi i' hi' hc
    by_cases h6 : i' ∈ P
    · have h7 := hcol i' h6
      simp only [h6, ite_true]
      by_cases h5 : i = x
      · rw [h5]; exact (heU i' h6).2.2.1
      · have hc' : c i = j := by simp only [h5, ite_false] at hc; rw [hc]; exact h7
        rw [← hins] at hi
        exact (heU i' h6).2.2.2 i ((mem_insert.mp hi).resolve_left h5) hc'
    · obtain ⟨h7, h8⟩ := hmem i' hi' h6
      simp only [h6, ite_false]
      simp only [h8, ite_false] at hc
      by_cases h5 : i = x
      · rw [h5]
        simp only [h5, ite_true] at hc
        intro hE
        refine h6 ?_
        rw [hP, hR]
        exact mem_insert_of_mem (mem_filter.mpr ⟨h7, hc.symm, hE⟩)
      · simp only [h5, ite_false] at hc
        rw [← hins] at hi
        exact h4 i ((mem_insert.mp hi).resolve_left h5) i' h7 hc

/-- if `H` needs at least `q + 2` classes, it has many rows with few non-neighbours among the low columns -/
theorem Sp.critical (s : Sp κ g p q vX vY E A D H K) (hpm : PM E A D f f') (hc : q + 2 ≤ B E H (D \ K)) :
    1 ≤ q ∧ ∃ H₀ ⊆ H, 2 * q + 4 ≤ H₀.card ∧ ∀ x ∈ H₀, (D \ K).card + 1 ≤ dg E (D \ K) x + H₀.card := by
  classical
  have hq : 1 ≤ q := by
    by_contra hq
    have := B_le (s.qzero (by omega)); omega
  refine ⟨hq, ?_⟩
  have hfi := s.coverable hpm
  obtain ⟨H₀, hH₀, hmin⟩ := exists_min_image (H.powerset.filter fun T => B E H (D \ K) ≤ B E T (D \ K)) card
    ⟨H, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, le_rfl⟩⟩
  obtain ⟨hH₀', hB₀⟩ := mem_filter.mp hH₀
  have hH₀H := mem_powerset.mp hH₀'
  have hfi₀ : Fi E H₀ (D \ K) := hfi.mono hH₀H subset_rfl
  have h1 : ∀ x ∈ H₀, (D \ K).card + 1 ≤ dg E (D \ K) x + H₀.card := by
    intro x hx
    by_contra hlt
    have h2 : B E (H₀.erase x) (D \ K) < B E H (D \ K) := by
      by_contra hge
      have := hmin (H₀.erase x) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hH₀H), by omega⟩)
      have := card_erase_lt_of_mem hx
      omega
    have h3 : Cov E (H₀.erase x) (D \ K) (B E H (D \ K) - 1) :=
      (hfi₀.mono (erase_subset x H₀) subset_rfl).covB.mono subset_rfl subset_rfl (by omega)
    have h4 := B_le (h3.rearrange hx (fun y hy => by
      have h5 := s.lowC y hy
      have h6 := dg_mono (E := tr E) (hH₀H.trans s.hH) y
      omega) (by omega))
    omega
  refine ⟨H₀, hH₀H, ?_, h1⟩
  by_contra hlt
  have h2 := s.joined hH₀H (fun x hx => s.complete hpm hq (hH₀H hx) (by omega) (h1 x hx)) hfi₀ (s.flip.coverable hpm.flip)
  have h3 := s.finish (hfi.covB) (s.flip.coverable hpm.flip).covB
  omega

end BCGConjecture
