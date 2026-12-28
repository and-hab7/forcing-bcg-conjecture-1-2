module

public import BCGConjecture.Adj

/-!
# Low and high vertices of a minimal counterexample
-/

@[expose] public section

open Finset

namespace BCGConjecture

variable {E : Rel} {A D H K : Finset ℕ} {κ g p q vX vY : ℕ} {x y : ℕ}

theorem CE.gapdeg (h : CE κ g E A D) (hx : x ∈ A) (hy : y ∈ D) :
    ((dg E D x : ℤ) + dg (tr E) A y ≤ κ - 1 - g ∧ ¬ E x y) ∨
      Lm κ g A.card D.card + κ - 1 ≤ (dg E D x : ℤ) + dg (tr E) A y := by
  by_cases hE : E x y
  · right; have := h.gap_adj hx hy hE; unfold wt at this; linarith
  · rcases h.gap_nonadj hx hy hE with h1 | h1 <;> unfold wt at h1
    · left; exact ⟨by linarith, hE⟩
    · right; linarith

/-- a minimal counterexample has as many rows as columns -/
theorem CE.eq (h : CE κ g E A D) : A.card = D.card := by
  by_contra hne
  have hlt : A.card < D.card := lt_of_le_of_ne h.hmn hne
  have hκ := h.hκ
  have hm := h.card_lt
  have hLm : (κ : ℤ) + 1 + (D.card - A.card) ≤ Lm κ g A.card D.card := by
    unfold Lm
    have h1 : (0 : ℤ) ≤ ((κ : ℤ) - 1) * g := mul_nonneg (by omega) (by omega)
    have h2 : (0 : ℤ) ≤ (g : ℤ) * (D.card - A.card) := mul_nonneg (by omega) (by omega)
    linarith
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ A, dg E D x = 0 := by
    by_contra hall
    push Not at hall
    have h1 : ∀ x ∈ A, D.card - A.card + κ ≤ dg E D x := by
      intro x hx
      obtain ⟨y, hy, hE⟩ : ∃ y ∈ D, E x y := by
        by_contra hc
        push Not at hc
        exact hall x hx (dg_zero hc)
      have h2 := h.gap_adj hx hy hE
      have h3 := h.col_le hlt hy
      unfold wt at h2
      omega
    have h4 : A.card * (D.card - A.card + κ) ≤ edges E A D := by
      unfold edges; rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ h1
    have h5 : edges E A D ≤ D.card * κ := by
      rw [← sum_tr, ← smul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun y hy => ?_
      have := h.col_le hlt hy; omega
    have h6 := h4.trans h5
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
    have h7 : D.card - A.card = d + 1 := by omega
    obtain ⟨m', hm'⟩ := Nat.exists_eq_add_of_le hm
    rw [h7, hd, hm'] at h6
    nlinarith
  have hcol : ∀ y ∈ D, dg (tr E) A y + 1 ≤ κ := by
    intro y hy
    have h1 := h.col_le hlt hy
    rcases h.gapdeg hx hy with ⟨h2, _⟩ | h2 <;> omega
  have hfi : Fi E (A.erase x) D := h.fi.mono (erase_subset _ _) subset_rfl
  have c1 : (A.erase x).card = A.card - 1 := card_erase_of_mem hx
  have hB : B E (A.erase x) D ≤ κ + 1 := by
    by_contra hc
    have i1 := h.ih E (A.erase x) D (κ + 2) (by omega) hfi (by omega) (by omega)
    have c1' : ((A.erase x).card : ℤ) = A.card - 1 := by omega
    have e1 := edges_mono (E := E) (erase_subset x A) (subset_refl D)
    have he := h.he
    rw [c1'] at i1
    unfold F2 at *
    push_cast at *
    have : (edges E (A.erase x) D : ℤ) ≤ edges E A D := by exact_mod_cast e1
    linarith
  obtain ⟨D', hD', hc', hcov⟩ := (hfi.B_le_iff.mp hB).tight
  obtain ⟨y, hy, hyD'⟩ : ∃ y ∈ D, y ∉ D' := by
    by_contra hc
    push Not at hc
    have := card_le_card (show D ⊆ D' from hc); omega
  have h1 := dg_mono (E := E) hD' x
  have h2 := dg_mono (E := tr E) (erase_subset x A) y
  have h3 := hcol y hy
  have := hcov.insertPair (notMem_erase x A) hyD' (dg_eq_zero hx0 y hy) (by omega)
  rw [insert_erase hx] at this
  have := h.hB.trans (B_le (this.mono subset_rfl (insert_subset hy hD') le_rfl))
  omega

theorem CE.flip (h : CE κ g E A D) : CE κ g (tr E) D A := by
  have hc := h.eq
  refine ⟨h.hκ, hc.ge, h.fi.flip hc.ge, ?_, ?_, ?_⟩
  · exact h.hB.trans (B_le ((h.fi.flip hc.ge).covB.flip hc.le))
  · rw [edges_tr, ← hc]; have := h.he; rwa [← hc] at this
  · intro E' A' D' k' h1 h2 h3 h4
    refine h.ih E' A' D' k' h1 h2 h3 ?_
    rw [edges_tr] at h4; omega

/-- the value of `λ` for `m = n` -/
def lam (κ g : ℤ) : ℤ := κ + 1 + (κ - 1) * g

theorem Lm_eq (κ g n : ℤ) : Lm κ g n n = lam κ g := by unfold Lm lam; ring

/-- low vertices (rows `A \ H` of degree at most `p`, columns `D \ K` of degree at most `q`) and high vertices
(rows `H`, columns `K`) -/
structure Sp (κ g p q vX vY : ℕ) (E : Rel) (A D H K : Finset ℕ) : Prop where
  ce : CE κ g E A D
  hpq : p + q + 1 = κ
  hH : H ⊆ A
  hK : K ⊆ D
  lowR : ∀ x ∈ A \ H, dg E D x ≤ p
  lowC : ∀ y ∈ D \ K, dg (tr E) A y ≤ q
  neR : (A \ H).Nonempty
  neC : (D \ K).Nonempty
  split : ∀ x ∈ A \ H, ∀ y ∈ D \ K, ¬ E x y
  hvX : vX ≤ p
  hvY : vY ≤ q
  exR : ∀ x ∈ A \ H, p ≤ dg E D x + vX
  exC : ∀ y ∈ D \ K, q ≤ dg (tr E) A y + vY
  hiR : ∀ x ∈ H, (p : ℤ) + lam κ g + vY ≤ dg E D x
  hiC : ∀ y ∈ K, (q : ℤ) + lam κ g + vX ≤ dg (tr E) A y

theorem Sp.flip (s : Sp κ g p q vX vY E A D H K) : Sp κ g q p vY vX (tr E) D A K H where
  ce := s.ce.flip
  hpq := by have := s.hpq; omega
  hH := s.hK
  hK := s.hH
  lowR := s.lowC
  lowC := s.lowR
  neR := s.neC
  neC := s.neR
  split := fun x hx y hy => s.split y hy x hx
  hvX := s.hvY
  hvY := s.hvX
  exR := s.exC
  exC := s.exR
  hiR := s.hiC
  hiC := s.hiR

theorem CE.exists_split (h : CE κ g E A D) :
    ∃ p q vX vY H K, Sp κ g p q vX vY E A D H K := by
  classical
  have hκ := h.hκ
  have hm := h.card_lt
  have hmn := h.eq
  have hgap : ∀ x ∈ A, ∀ y ∈ D, ((dg E D x : ℤ) + dg (tr E) A y ≤ κ - 1 - g ∧ ¬ E x y) ∨
      lam κ g + κ - 1 ≤ (dg E D x : ℤ) + dg (tr E) A y := by
    intro x hx y hy
    have := h.gapdeg hx hy
    rwa [hmn, Lm_eq] at this
  have hlam : (κ : ℤ) + 1 ≤ lam κ g := by
    have := h.lam_pos; rwa [hmn, Lm_eq] at this
  obtain ⟨a₀, ha₀, hmina⟩ := exists_min_image A (dg E D) (card_pos.mp (by omega))
  obtain ⟨b₀, hb₀, hminb⟩ := exists_min_image D (dg (tr E) A) (card_pos.mp (by omega))
  have hsum : dg E D a₀ + dg (tr E) A b₀ + 1 ≤ κ := by
    by_contra hc
    have hall : ∀ x ∈ A, ∀ y ∈ D, 2 * κ ≤ dg E D x + dg (tr E) A y := by
      intro x hx y hy
      have h1 := hmina x hx
      have h2 := hminb y hy
      rcases hgap x hx y hy with ⟨h3, _⟩ | h3 <;> omega
    have e1 : A.card * dg E D a₀ ≤ edges E A D := by
      unfold edges; rw [← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hmina
    have e2 : D.card * dg (tr E) A b₀ ≤ edges E A D := by
      rw [← sum_tr, ← smul_eq_mul]; exact card_nsmul_le_sum _ _ _ hminb
    have e3 : A.card * (2 * κ) ≤ edges E A D + A.card * dg (tr E) A b₀ := by
      have h1 := sum_le_sum fun x hx => hall x hx b₀ hb₀
      rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
      exact h1
    have e4 : D.card * (2 * κ) ≤ edges E A D + D.card * dg E D a₀ := by
      have h1 := sum_le_sum fun y hy => hall a₀ ha₀ y hy
      rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul, sum_tr] at h1
      omega
    have he := h.he
    rw [hmn] at he e1 e3
    unfold F2 at he
    have e5 : D.card * κ ≤ edges E A D := by
      have : D.card * (2 * κ) = 2 * (D.card * κ) := by ring
      omega
    have e5' : (D.card : ℤ) * κ ≤ edges E A D := by exact_mod_cast e5
    nlinarith
  obtain ⟨xp, hxp, hmax⟩ := exists_max_image (A.filter fun x => dg E D x + dg (tr E) A b₀ + 1 ≤ κ) (dg E D)
    ⟨a₀, mem_filter.mpr ⟨ha₀, hsum⟩⟩
  obtain ⟨hxpA, hxp1⟩ := mem_filter.mp hxp
  have hp0 := hmina xp hxpA
  obtain ⟨p, hp⟩ : ∃ p, p = dg E D xp := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, p + q + 1 = κ := ⟨κ - 1 - p, by omega⟩
  have hR : ∀ x ∈ A \ A.filter (fun x => p < dg E D x), x ∈ A ∧ dg E D x ≤ p := fun x hx => by
    simp only [mem_sdiff, mem_filter, not_and, not_lt] at hx; exact ⟨hx.1, hx.2 hx.1⟩
  have hC : ∀ y ∈ D \ D.filter (fun y => q < dg (tr E) A y), y ∈ D ∧ dg (tr E) A y ≤ q := fun y hy => by
    simp only [mem_sdiff, mem_filter, not_and, not_lt] at hy; exact ⟨hy.1, hy.2 hy.1⟩
  refine ⟨p, q, p - dg E D a₀, q - dg (tr E) A b₀, A.filter (fun x => p < dg E D x),
    D.filter (fun y => q < dg (tr E) A y), h, hq, filter_subset _ _, filter_subset _ _,
    fun x hx => (hR x hx).2, fun y hy => (hC y hy).2, ⟨a₀, ?_⟩, ⟨b₀, ?_⟩, ?_, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · simp only [mem_sdiff, mem_filter, not_and, not_lt]; exact ⟨ha₀, fun _ => by omega⟩
  · simp only [mem_sdiff, mem_filter, not_and, not_lt]; exact ⟨hb₀, fun _ => by omega⟩
  · intro x hx y hy
    obtain ⟨h1, h2⟩ := hR x hx
    obtain ⟨h3, h4⟩ := hC y hy
    rcases hgap x h1 y h3 with ⟨_, h5⟩ | h5
    · exact h5
    · omega
  · intro x hx; have := hmina x (hR x hx).1; omega
  · intro y hy; have := hminb y (hC y hy).1; omega
  · intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    have h3 : κ < dg E D x + dg (tr E) A b₀ + 1 := by
      by_contra hc
      have := hmax x (mem_filter.mpr ⟨h1, by omega⟩); omega
    rcases hgap x h1 b₀ hb₀ with ⟨h5, _⟩ | h5 <;> omega
  · intro y hy
    obtain ⟨h1, h2⟩ := mem_filter.mp hy
    have h3 : κ < dg E D a₀ + dg (tr E) A y + 1 := by
      rcases hgap xp hxpA y h1 with ⟨h5, _⟩ | h5 <;> omega
    rcases hgap a₀ ha₀ y h1 with ⟨h5, _⟩ | h5 <;> omega

/-! ### three counts, first as statements about integers -/

section arith

variable {κ g n h b t p q vX vY e : ℤ}

/-- upper bound for the number `e` of edges at the low columns -/
theorem omega_arith (hn : n = h + b + t) (hpq : p + q + 1 = κ)
    (H : h * (p + lam κ g + vY) + (b + t) * (p - vX) + b * (q + lam κ g + vX) + e
      ≤ 2 * κ * n - κ * (κ + 1) - 2 * g) :
    e ≤ q * (h + t) - (κ * (κ + 1) + 2 * g + (κ - 1) * n * g) - h * vY + t * (lam κ g + vX) := by
  subst hn
  obtain rfl : p = κ - 1 - q := by linarith
  unfold lam at *
  nlinarith

theorem delta_arith (hle : e ≤ q * (h + t) - (κ * (κ + 1) + 2 * g + (κ - 1) * n * g) - h * vY + t * (lam κ g + vX))
    (hge : (h + t) * (q - vY) ≤ e) :
    κ * (κ + 1) + 2 * g + (κ - 1) * n * g ≤ t * (lam κ g + vX + vY) := by
  nlinarith

theorem a_arith (hκ : 1 ≤ κ) (hg : 0 ≤ g) (hn : 2 * κ + 2 + κ * g ≤ n) (hpq : p + q + 1 = κ)
    (hX : vX ≤ p) (hY : vY ≤ q) (hX0 : 0 ≤ vX) (hY0 : 0 ≤ vY)
    (H : κ * (κ + 1) + 2 * g + (κ - 1) * n * g ≤ t * (lam κ g + vX + vY)) : κ + 1 ≤ 2 * t := by
  by_contra hc
  unfold lam at H
  have hA : 0 ≤ (κ - 1) * g := mul_nonneg (by linarith) hg
  have h1 : 0 < κ + 1 + (κ - 1) * g + vX + vY := by linarith
  have h2 : κ + 1 + (κ - 1) * g + vX + vY ≤ 2 * κ + (κ - 1) * g := by linarith
  have h3 : 2 * t ≤ κ := by linarith [not_le.mp hc]
  have h4 : 2 * t * (κ + 1 + (κ - 1) * g + vX + vY) ≤ κ * (2 * κ + (κ - 1) * g) :=
    (mul_le_mul_of_nonneg_right h3 h1.le).trans (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hn' : κ ≤ 2 * n := by nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ κ) hg]
  nlinarith [mul_le_mul_of_nonneg_left hn' hA]

theorem c_arith (hκ : 1 ≤ κ) (hg : 0 ≤ g) (hpq : p + q + 1 = κ) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hX : vX ≤ p) (hY0 : 0 ≤ vY) (htn : t ≤ n) (ht0 : 0 ≤ t)
    (hle : e ≤ q * (h + t) - (κ * (κ + 1) + 2 * g + (κ - 1) * n * g) - h * vY + t * (lam κ g + vX))
    (H : κ * (κ + 1) + 2 * g + (κ - 1) * n * g ≤ t * (lam κ g + vX + vY))
    (hs : h * (t + 1) ≤ e) : h ≤ κ * (2 * t - κ - 1) := by
  unfold lam at *
  have hA : 0 ≤ (κ - 1) * g := mul_nonneg (by linarith) hg
  have h1 : t * ((κ - 1) * g) ≤ n * ((κ - 1) * g) := mul_le_mul_of_nonneg_right htn hA
  have h2 : 0 < t + 1 - q + vY := by
    by_contra hc
    push Not at hc
    have h3 : t ≤ κ - 2 - (p + vY) := by linarith
    have h4 : κ * (κ + 1) ≤ t * (κ + 1 + (p + vY)) := by
      have : t * vX ≤ t * p := mul_le_mul_of_nonneg_left hX ht0
      nlinarith
    have h5 : t * (κ + 1 + (p + vY)) ≤ (κ - 2 - (p + vY)) * (κ + 1 + (p + vY)) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    nlinarith [mul_nonneg (add_nonneg hp hY0) (add_nonneg hp hY0), add_nonneg hp hY0]
  have h5 : h * 1 ≤ h * (t + 1 - q + vY) := mul_le_mul_of_nonneg_left (by linarith) hh
  have h6 : t * (q + vX) ≤ t * (κ - 1) := mul_le_mul_of_nonneg_left (by linarith) ht0
  nlinarith

end arith

/-- number of edges at the low columns -/
noncomputable def eY (E : Rel) (A D K : Finset ℕ) : ℕ := edges E A (D \ K)

namespace Sp

variable (s : Sp κ g p q vX vY E A D H K)
include s

theorem n_eq : (A.card : ℤ) = D.card := by exact_mod_cast s.ce.eq
theorem cN : ((D \ K).card : ℤ) = D.card - K.card := by
  rw [card_sdiff_of_subset s.hK, Nat.cast_sub (card_le_card s.hK)]
theorem cM : ((A \ H).card : ℤ) = D.card - H.card := by
  rw [card_sdiff_of_subset s.hH, Nat.cast_sub (card_le_card s.hH), s.n_eq]

theorem edges_eq : 2 * (edges E A D : ℤ) = 2 * κ * D.card - κ * (κ + 1) - 2 * g := by
  have := s.ce.he
  rw [s.n_eq] at this
  unfold F2 at this
  linarith

theorem lam_le : lam κ g ≤ V κ g D.card := by
  have := s.ce.lam_le; rwa [s.n_eq, Lm_eq] at this

theorem lam_ge : (κ : ℤ) + 1 ≤ lam κ g := by
  have := s.ce.lam_pos; rwa [s.n_eq, Lm_eq] at this

theorem n_ge : 2 * (κ : ℤ) + 2 + κ * g ≤ D.card := by
  have := s.lam_le; unfold lam V at this; linarith

theorem eY_eq : eY E A D K = edges E H (D \ K) := by
  have h1 := edges_split_left (E := E) (D := D \ K) s.hH
  rw [edges_none s.split] at h1
  unfold eY; omega

theorem eY_le : (eY E A D K : ℤ) ≤ q * (D.card - K.card) := by
  rw [← s.cN]; unfold eY; rw [← sum_tr]
  have : ∑ y ∈ D \ K, dg (tr E) A y ≤ (D \ K).card * q := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ s.lowC
  calc _ ≤ (((D \ K).card * q : ℕ) : ℤ) := by exact_mod_cast this
    _ = _ := by push_cast; ring

theorem eY_ge : ((D.card : ℤ) - K.card) * (q - vY) ≤ eY E A D K := by
  rw [← s.cN]; unfold eY; rw [← sum_tr]
  push_cast
  rw [← nsmul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun y hy => ?_
  have := s.exC y hy; omega

theorem highC_edges : (K.card : ℤ) * (q + lam κ g + vX) ≤ edges E A K := by
  rw [← sum_tr]; push_cast; rw [← nsmul_eq_mul]
  exact card_nsmul_le_sum _ _ _ s.hiC

theorem eY_bound : (eY E A D K : ℤ) ≤ q * (H.card + (D.card - H.card - K.card))
    - (κ * (κ + 1) + 2 * g + (κ - 1) * D.card * g) - H.card * vY
    + (D.card - H.card - K.card) * (lam κ g + vX) := by
  refine omega_arith (b := K.card) (p := p) (by ring) (by exact_mod_cast s.hpq) ?_
  have h1 := s.highC_edges
  have h2 := s.flip.highC_edges
  have h3 := s.flip.eY_ge
  rw [edges_tr] at h2
  unfold eY at h3
  rw [edges_tr, s.n_eq] at h3
  have e1 := edges_split_left (E := E) (D := D) s.hH
  have e2 := edges_split_right (E := E) (A := A) s.hK
  have e1' : (edges E A D : ℤ) = edges E (A \ H) D + edges E H D := by exact_mod_cast e1
  have e2' : (edges E A D : ℤ) = eY E A D K + edges E A K := by unfold eY; exact_mod_cast e2
  have e3 := s.edges_eq
  have h4 : ((K.card : ℤ) + (D.card - H.card - K.card)) = D.card - H.card := by ring
  rw [h4]
  linarith

theorem delta : (κ : ℤ) * (κ + 1) + 2 * g + (κ - 1) * D.card * g
    ≤ (D.card - H.card - K.card) * (lam κ g + vX + vY) := by
  refine delta_arith s.eY_bound ?_
  have := s.eY_ge
  have h : ((H.card : ℤ) + (D.card - H.card - K.card)) = D.card - K.card := by ring
  rw [h]; exact this

/-- there are at least `(κ + 1) / 2` more low columns than high rows -/
theorem t_ge : (κ : ℤ) + 1 ≤ 2 * (D.card - H.card - K.card) :=
  a_arith (p := p) (q := q) (by exact_mod_cast s.ce.hκ) (by positivity) s.n_ge (by exact_mod_cast s.hpq)
    (by exact_mod_cast s.hvX) (by exact_mod_cast s.hvY) (by positivity) (by positivity) s.delta

/-- upper bound for the number of high columns, sharp form -/
theorem b_le' : 2 * ((q : ℤ) + 1) * K.card
    ≤ 2 * (p + 1) * (D.card - K.card) + 2 * (q * (D.card - K.card) - eY E A D K) - κ * (κ + 1) := by
  have h1 := s.highC_edges
  have e2 := edges_split_right (E := E) (A := A) s.hK
  have e2' : (edges E A D : ℤ) = eY E A D K + edges E A K := by unfold eY; exact_mod_cast e2
  have e3 := s.edges_eq
  have h2 : (K.card : ℤ) * (q + (κ + 1)) ≤ K.card * (q + lam κ g + vX) :=
    mul_le_mul_of_nonneg_left (by linarith [s.lam_ge, (by positivity : (0 : ℤ) ≤ vX)]) (by positivity)
  have hg : (0 : ℤ) ≤ g := by positivity
  have hp : (p : ℤ) = κ - 1 - q := by have := s.hpq; omega
  rw [hp]
  nlinarith

/-- upper bound for the number of high columns -/
theorem b_le : 2 * ((q : ℤ) + 1) * K.card ≤ 2 * κ * (D.card - K.card) - κ * (κ + 1) := by
  have h1 := s.b_le'
  have h2 := s.ce.hκ
  have hpq : (κ : ℤ) = p + q + 1 := by exact_mod_cast s.hpq.symm
  have h3 : (0 : ℤ) ≤ eY E A D K := by positivity
  have h4 : 2 * (κ : ℤ) * (D.card - K.card) = 2 * (p + 1) * (D.card - K.card) + 2 * (q * (D.card - K.card)) := by
    rw [hpq]; ring
  linarith

/-- upper bound for the number of high rows -/
theorem h_le (hs : (H.card : ℤ) * (D.card - H.card - K.card + 1) ≤ eY E A D K) :
    (H.card : ℤ) ≤ κ * (2 * (D.card - H.card - K.card) - κ - 1) :=
  c_arith (p := p) (q := q) (vX := vX) (vY := vY) (by exact_mod_cast s.ce.hκ) (by positivity)
    (by exact_mod_cast s.hpq) (by positivity) (by positivity) (by exact_mod_cast s.hvX) (by positivity)
    (by linarith [(by positivity : (0 : ℤ) ≤ H.card), (by positivity : (0 : ℤ) ≤ K.card)])
    (by linarith [s.t_ge, (by positivity : (0 : ℤ) ≤ κ)]) s.eY_bound s.delta hs

end Sp

end BCGConjecture
