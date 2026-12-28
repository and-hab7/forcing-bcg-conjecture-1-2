module

public import BCGConjecture.Complete

/-!
# The end of the proof
-/

@[expose] public section

open Finset

namespace BCGConjecture

variable {E : Rel} {A D H K H₀ : Finset ℕ} {κ g p q vX vY a : ℕ} {f f' : ℕ → ℕ}

section arith

theorem cap_arith {N c q a : ℤ} (ha : 2 ≤ a) (hq : 0 ≤ q) (hN : a * (q + 1) + 1 ≤ N)
    (hc : c * (N + 1 - q - a) ≤ q * N) : c ≤ N - a := by
  by_contra hlt
  obtain ⟨u, hu⟩ : ∃ u, u = N - a + 1 := ⟨_, rfl⟩
  have h1 : u ≤ c := by omega
  have h2 : a * q + 2 ≤ u := by linarith
  have h3 : 2 * q ≤ a * q := mul_le_mul_of_nonneg_right ha hq
  have h4 : u * (N + 1 - q - a) ≤ c * (N + 1 - q - a) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h5 : (2 * q + 2) * u ≤ u * u := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h6 : N = u + a - 1 := by linarith
  rw [h6] at h4 hc
  linarith [show u * (u + a - 1 + 1 - q - a) = u * u - q * u by ring,
    show q * (u + a - 1) = q * u + a * q - q by ring, show (2 * q + 2) * u = q * u + q * u + 2 * u by ring]

variable {κ p q h h₀ t N e : ℤ}

theorem pos_right {x y : ℤ} (hx : 0 ≤ x) (h : 0 < x * y) : 0 < y := by
  by_contra hc
  have := mul_nonpos_of_nonneg_of_nonpos hx (not_lt.mp hc)
  linarith

/-- the estimate `small_arith`, the case `h₀ = 2q + 4` -/
theorem small1 (hκ : q + 1 ≤ κ) (hq : 1 ≤ q) (he0 : 0 ≤ e)
    (he : (2 * q + 4) * (N - (2 * q + 4) + 1) ≤ e) (heq : e ≤ q * N) :
    (κ + 1) * N + (q * N - e) ≤ (κ + 4) * (q + 1) * (κ + 1) := by
  have h1 : (q + 4) * N ≤ (q + 4) * (4 * q + 4) := by nlinarith
  have h2 : N ≤ 4 * q + 4 := le_of_mul_le_mul_left h1 (by linarith)
  have h3 : (κ + 1 + q) * N ≤ (κ + 1 + q) * (4 * q + 4) := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h4 : 0 ≤ κ * κ + κ - 4 * q := by nlinarith
  have h5 : 0 ≤ (q + 1) * (κ * κ + κ - 4 * q) := mul_nonneg (by linarith) h4
  linarith [show (κ + 4) * (q + 1) * (κ + 1) = (κ + 1 + q) * (4 * q + 4) + (q + 1) * (κ * κ + κ - 4 * q) by ring]

/-- the estimate `small_arith`, the case `h₀ = h`, `t ≥ q` -/
theorem small2 (hκ : q + 1 ≤ κ) (hq : 1 ≤ q) (hh : 2 * q + 4 ≤ h) (htq : q ≤ t)
    (he : h * (t + 1) ≤ e) (heq : e ≤ q * (h + t)) :
    (κ + 1) * (h + t) + (q * (h + t) - e) ≤ (κ + 4) * (q + 1) * (κ + 1) := by
  obtain ⟨s, hs⟩ : ∃ s, s = t + 1 - q := ⟨_, rfl⟩
  obtain rfl : t = s + q - 1 := by linarith
  have hs1 : 1 ≤ s := by linarith
  have h1 : h * s ≤ q * (s + q - 1) := by linarith [show h * (s + q - 1 + 1) = h * s + q * h by ring]
  have h2 : (2 * q + 4) * s ≤ h * s := mul_le_mul_of_nonneg_right hh (by linarith)
  have hsq : s ≤ q := by
    by_contra hlt
    have h3 : (q + 4) * (q + 1) ≤ (q + 4) * s := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have h3 : (κ + 1) * (h + (s + q - 1)) + (q * (h + (s + q - 1)) - e)
      ≤ h * (κ + 1 - s) + (κ + 1 + q) * (s + q - 1) := by
    linarith [show h * (κ + 1 - s) + (κ + 1 + q) * (s + q - 1)
      = (κ + 1) * (h + (s + q - 1)) + q * (h + (s + q - 1)) - h * (s + q - 1 + 1) by ring]
  refine h3.trans (le_of_mul_le_mul_left ?_ (show 0 < s by linarith))
  have h4 : h * s * (κ + 1 - s) ≤ q * (s + q - 1) * (κ + 1 - s) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have h5 : (s + q - 1) * (q + s) ≤ (q + 5) * (q + 1) * s := by
    have e1 : s * s ≤ q * s := mul_le_mul_of_nonneg_right hsq (by linarith)
    have e2 : q * (q - 1) * 1 ≤ q * (q - 1) * s :=
      mul_le_mul_of_nonneg_left hs1 (mul_nonneg (by linarith) (by linarith))
    nlinarith
  have h6 : (q + 5) * (q + 1) * s ≤ (κ + 4) * (q + 1) * s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
  have h7 : (s + q - 1) * (q + s) * (κ + 1) ≤ (κ + 4) * (q + 1) * s * (κ + 1) :=
    mul_le_mul_of_nonneg_right (h5.trans h6) (by linarith)
  linarith [show s * (h * (κ + 1 - s) + (κ + 1 + q) * (s + q - 1))
      = h * s * (κ + 1 - s) + s * ((κ + 1 + q) * (s + q - 1)) by ring,
    show q * (s + q - 1) * (κ + 1 - s) + s * ((κ + 1 + q) * (s + q - 1)) = (s + q - 1) * (q + s) * (κ + 1) by ring,
    show s * ((κ + 4) * (q + 1) * (κ + 1)) = (κ + 4) * (q + 1) * s * (κ + 1) by ring]

/-- the estimate `small_arith`, the case `h₀ = h`, `t ≤ q - 1` -/
theorem small3 (hκ : q + 1 ≤ κ) (hq : 1 ≤ q) (htq : t ≤ q - 1)
    (he : h * (t + 1) ≤ e) (hc : h ≤ κ * (2 * t - κ - 1)) :
    (κ + 1) * (h + t) + (q * (h + t) - e) ≤ (κ + 4) * (q + 1) * (κ + 1) := by
  obtain ⟨r, hr⟩ : ∃ r, r = q - 1 - t := ⟨_, rfl⟩
  obtain rfl : t = q - 1 - r := by linarith
  have hr0 : 0 ≤ r := by linarith
  have h1 : (κ + 1) * (h + (q - 1 - r)) + (q * (h + (q - 1 - r)) - e)
      ≤ h * (κ + 1 + r) + (κ + 1 + q) * (q - 1 - r) := by
    linarith [show h * (κ + 1 + r) + (κ + 1 + q) * (q - 1 - r)
      = (κ + 1) * (h + (q - 1 - r)) + q * (h + (q - 1 - r)) - h * (q - 1 - r + 1) by ring]
  have h2 : h * (κ + 1 + r) ≤ κ * (2 * (q - 1 - r) - κ - 1) * (κ + 1 + r) :=
    mul_le_mul_of_nonneg_right hc (by linarith)
  have h3 : 0 ≤ r * (2 * κ + 2 + 2 * r - (2 * q - κ - 3)) := mul_nonneg hr0 (by linarith)
  have h4 : 0 ≤ κ * (r * (2 * κ + 2 + 2 * r - (2 * q - κ - 3))) := mul_nonneg (by linarith) h3
  have h5 : κ * (2 * (q - 1 - r) - κ - 1) * (κ + 1 + r) ≤ κ * (2 * q - κ - 3) * (κ + 1) := by
    linarith [show κ * (2 * (q - 1 - r) - κ - 1) * (κ + 1 + r)
      = κ * (2 * q - κ - 3) * (κ + 1) - κ * (r * (2 * κ + 2 + 2 * r - (2 * q - κ - 3))) by ring]
  have h6 : (κ + 1 + q) * (q - 1 - r) ≤ 2 * (κ + 1) * q := by
    have e1 : (κ + 1 + q) * (q - 1 - r) ≤ (κ + 1 + q) * q := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : (κ + 1 + q) * q ≤ 2 * (κ + 1) * q := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have h7 : 0 ≤ κ * κ + 4 * κ + 4 - κ * q + 2 * q := by nlinarith
  have h8 : 0 ≤ (κ * κ + 4 * κ + 4 - κ * q + 2 * q) * (κ + 1) := mul_nonneg h7 (by linarith)
  linarith [show (κ + 4) * (q + 1) * (κ + 1) = κ * (2 * q - κ - 3) * (κ + 1) + 2 * (κ + 1) * q
    + (κ * κ + 4 * κ + 4 - κ * q + 2 * q) * (κ + 1) by ring]

/-- upper bound for the number of low columns, for integers -/
theorem small_arith (hκ : q + 1 ≤ κ) (hq : 1 ≤ q) (h0 : 2 * q + 4 ≤ h₀) (hh : h₀ ≤ h)
    (he : h₀ * (h + t - h₀ + 1) ≤ e) (he0 : 0 ≤ e) (heq : e ≤ q * (h + t))
    (hc : h * (t + 1) ≤ e → h ≤ κ * (2 * t - κ - 1)) :
    (κ + 1) * (h + t) + (q * (h + t) - e) ≤ (κ + 4) * (q + 1) * (κ + 1) := by
  by_cases h1 : (2 * q + 4) * (h + t - (2 * q + 4) + 1) ≤ e
  · exact small1 hκ hq he0 h1 heq
  · have h2 : h * (t + 1) ≤ e := by
      by_contra h2
      push Not at h1 h2
      have h3 : 0 < (h₀ - (2 * q + 4)) * (h₀ + (2 * q + 4) - (h + t) - 1) := by
        linarith [show (h₀ - (2 * q + 4)) * (h₀ + (2 * q + 4) - (h + t) - 1)
          = (2 * q + 4) * (h + t - (2 * q + 4) + 1) - h₀ * (h + t - h₀ + 1) by ring]
      have h4 : 0 < (h - h₀) * ((h + t) + 1 - h - h₀) := by
        linarith [show (h - h₀) * ((h + t) + 1 - h - h₀) = h * (t + 1) - h₀ * (h + t - h₀ + 1) by ring]
      have h5 := pos_right (by linarith) h3
      have h6 := pos_right (by linarith) h4
      linarith
    by_cases htq : q ≤ t
    · exact small2 hκ hq (by linarith) htq h2 heq
    · exact small3 hκ hq (by omega) h2 (hc h2)

end arith

/-- sets of high rows are small if there are enough suitable low columns -/
theorem Sp.cap (s : Sp κ g p q vX vY E A D H K) (hpm : PM E A D f f') (ha1 : 1 ≤ a) (ha : a ≤ κ + 3)
    (haV : V κ g D.card < a * ((κ : ℤ) + 1)) (hH₀ : H₀ ⊆ H)
    (hc : a ≤ ((D \ K).filter fun y => f' y ∉ Ha E D H q a).card) : H₀.card < a * (q + 1) := by
  classical
  obtain ⟨C, hC, cC⟩ := exists_subset_card_eq hc
  have hCD : C ⊆ D \ K := hC.trans (filter_subset _ _)
  obtain ⟨W, hW⟩ : ∃ W, W = H₀.filter fun x => ∀ y ∈ C, ¬ E x y := ⟨_, rfl⟩
  have hWH : W ⊆ H₀ := by rw [hW]; exact filter_subset _ _
  have h1 : W.card < a := by
    by_contra hge
    obtain ⟨A₀, hA₀, cA₀⟩ := exists_subset_card_eq (not_lt.mp hge)
    refine s.pure hpm ((hA₀.trans hWH).trans hH₀) (fun y hy => mem_filter.mp (hC hy)) cA₀ cC ha1 ha haV ?_
    intro x hx y hy
    have := hA₀ hx
    rw [hW] at this
    exact (mem_filter.mp this).2 y hy
  have h2 : (H₀ \ W).card ≤ edges E H₀ C := by
    calc (H₀ \ W).card = ∑ x ∈ H₀ \ W, 1 := by simp
      _ ≤ edges E (H₀ \ W) C := by
          unfold edges
          refine sum_le_sum fun x hx => ?_
          obtain ⟨h3, h4⟩ := mem_sdiff.mp hx
          have : ¬ ∀ y ∈ C, ¬ E x y := fun h5 => h4 (by rw [hW]; exact mem_filter.mpr ⟨h3, h5⟩)
          push Not at this
          obtain ⟨y, hy, hE⟩ := this
          exact dg_pos hy hE
      _ ≤ _ := edges_mono sdiff_subset subset_rfl
  have h3 : edges E H₀ C ≤ a * q := by
    rw [← sum_tr, ← cC, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun y hy => ?_
    exact (dg_mono (E := tr E) (hH₀.trans s.hH) y).trans (s.lowC y (hCD hy))
  have h4 := card_sdiff_of_subset hWH
  have h5 := card_le_card hWH
  rw [Nat.mul_succ]
  omega

/-- there is no minimal counterexample in which `H` needs many classes -/
theorem Sp.false (s : Sp κ g p q vX vY E A D H K) (hpm : PM E A D f f') (hc : q + 2 ≤ B E H (D \ K)) : False := by
  classical
  obtain ⟨hq, H₀, hH₀, h0, hα⟩ := s.critical hpm hc
  have cN := s.cN
  have cM := s.cM
  have ht := s.t_ge
  have hn := s.n_ge
  have hκ : (κ : ℤ) = p + q + 1 := by have := s.hpq; omega
  have hq' : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have h0h := card_le_card hH₀
  have hg : (0 : ℤ) ≤ (κ : ℤ) * g := by positivity
  -- edges at the low columns
  have hsum : (H₀.card : ℤ) * ((D \ K).card - H₀.card + 1) ≤ eY E A D K := by
    have h1 : (H₀.card : ℤ) * ((D \ K).card - H₀.card + 1) ≤ edges E H₀ (D \ K) := by
      rw [← nsmul_eq_mul]; unfold edges; push_cast
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      have := hα x hx; omega
    have h2 := edges_mono (E := E) hH₀ (subset_refl (D \ K))
    have h3 := s.eY_eq
    omega
  have heY := s.eY_le
  rw [← cN] at heY
  -- the value of `a`
  obtain ⟨a, ha⟩ : ∃ a, a = D.card / (κ + 1) := ⟨_, rfl⟩
  have hdiv := Nat.div_add_mod D.card (κ + 1)
  have hmod := Nat.mod_lt D.card (show 0 < κ + 1 by omega)
  rw [← ha] at hdiv
  have hdiv' : ((κ : ℤ) + 1) * a ≤ D.card ∧ (D.card : ℤ) < (κ + 1) * a + κ + 1 := by
    constructor
    · exact_mod_cast (show (κ + 1) * a ≤ D.card by omega)
    · exact_mod_cast (show D.card < (κ + 1) * a + κ + 1 by omega)
  have ha2 : 2 ≤ a := by
    rw [ha, Nat.le_div_iff_mul_le (by omega)]
    have : 2 * ((κ : ℤ) + 1) ≤ D.card := by linarith
    exact_mod_cast this
  have haV : V κ g D.card < a * ((κ : ℤ) + 1) := by unfold V; linarith [hdiv'.2]
  -- upper bound for `a`
  have hsmall : a ≤ κ + 3 := by
    have h1 := small_arith (κ := κ) (q := q) (h := H.card) (h₀ := H₀.card) (t := (D \ K).card - H.card)
      (e := eY E A D K) (by omega) hq' (by exact_mod_cast h0) (by exact_mod_cast h0h)
      (by have e1 : (H.card : ℤ) + ((D \ K).card - H.card) = (D \ K).card := by ring
          rw [e1]; exact hsum) (by positivity)
      (by have e1 : (H.card : ℤ) + ((D \ K).card - H.card) = (D \ K).card := by ring
          rw [e1]; exact heY)
      (fun h => by
        have e1 : ((D \ K).card : ℤ) - H.card = D.card - H.card - K.card := by rw [cN]; ring
        rw [e1] at h ⊢; exact s.h_le h)
    have e1 : (H.card : ℤ) + ((D \ K).card - H.card) = (D \ K).card := by ring
    rw [e1] at h1
    have h2 := s.b_le'
    rw [← cN] at h2
    have h3 : ((q : ℤ) + 1) * D.card < (q + 1) * ((κ + 4) * (κ + 1)) := by
      have e2 : (D.card : ℤ) = (D \ K).card + K.card := by rw [cN]; ring
      have e3 : (p : ℤ) = κ - q - 1 := by linarith
      rw [e3] at h2
      rw [e2]
      have h4 : (0 : ℤ) < κ * (κ + 1) := by
        have : (0 : ℤ) < κ := by linarith
        positivity
      linarith [show 2 * (((κ : ℤ) - q - 1) + 1) * (D \ K).card = 2 * ((κ + 1) * (D \ K).card) - 2 * ((q + 1) * (D \ K).card) by ring,
        show 2 * ((q : ℤ) + 1) * K.card = 2 * ((q + 1) * K.card) by ring,
        show ((q : ℤ) + 1) * ((D \ K).card + K.card) = (q + 1) * (D \ K).card + (q + 1) * K.card by ring,
        show ((κ : ℤ) + 4) * (q + 1) * (κ + 1) = (q + 1) * ((κ + 4) * (κ + 1)) by ring]
    have h4 : (D.card : ℤ) < (κ + 4) * (κ + 1) := lt_of_mul_lt_mul_left h3 (by linarith)
    have h5 : D.card < (κ + 4) * (κ + 1) := by exact_mod_cast h4
    have := Nat.div_lt_of_lt_mul (show D.card < (κ + 1) * (κ + 4) by rw [mul_comm]; exact h5)
    omega
  -- lower bound for the number of low columns
  have ha2' : (2 : ℤ) ≤ a := by exact_mod_cast ha2
  have hb : (K.card : ℤ) + 1 ≤ a * (p + 1) := by
    by_contra hlt
    have h1 := cap_arith (N := (A \ H).card) (c := (Ha (tr E) A K p a).card) ha2' (Int.natCast_nonneg p)
      (by linarith) (s.flip.Ha_card a)
    have h2 := hpm.flip.card_filter (Q := A \ H) sdiff_subset (Ha (tr E) A K p a)
    have h3 := s.flip.cap hpm.flip (H₀ := K) (by omega) hsmall (by rw [s.ce.eq]; exact haV) subset_rfl (by omega)
    have h4 : (K.card : ℤ) < a * (p + 1) := by exact_mod_cast h3
    linarith
  have hN : (a : ℤ) * (q + 1) + 1 ≤ (D \ K).card := by
    rw [cN]
    have e1 : ((κ : ℤ) + 1) * a = a * (p + 1) + a * (q + 1) := by rw [hκ]; ring
    linarith [hdiv'.1]
  have hY₁ := hpm.card_filter (Q := D \ K) sdiff_subset (Ha E D H q a)
  have hY₂ := cap_arith ha2' (Int.natCast_nonneg q) hN (s.Ha_card a)
  have hh := s.cap hpm (by omega) hsmall haV hH₀ (by omega)
  obtain ⟨Y₁, hY₁d⟩ : ∃ Y₁, Y₁ = (D \ K).filter fun y => f' y ∉ Ha E D H q a := ⟨_, rfl⟩
  rw [← hY₁d] at hY₁
  rcases Nat.lt_or_ge a 3 with ha3 | ha3
  · obtain rfl : a = 2 := by omega
    omega
  -- counting
  have hcount : Y₁.card * (H₀.card - q).choose a ≤ (a - 1) * H₀.card.choose a := by
    refine double_count (tr E) Y₁ H₀ (H₀.card - q) a (a - 1) ?_ ?_
    · intro y hy
      rw [hY₁d] at hy
      refine ⟨H₀.filter fun x => ¬ E x y, filter_subset _ _, ?_, fun x hx => (mem_filter.mp hx).2⟩
      have h1 := card_filter_add_card_filter_not (s := H₀) (fun x => E x y)
      have h2 := s.lowC y (mem_filter.mp hy).1
      have h3 := dg_mono (E := tr E) (hH₀.trans s.hH) y
      have h4 : (H₀.filter fun x => E x y).card = dg (tr E) H₀ y := by unfold dg; congr
      omega
    · intro C hC cC X' hX' hE
      by_contra hlt
      obtain ⟨C', hC', cC'⟩ := exists_subset_card_eq (show a ≤ X'.card by omega)
      refine s.pure hpm (hC.trans hH₀) (fun y hy => ?_) cC cC' (by omega) hsmall haV fun x hx y hy => hE y (hC' hy) x hx
      have := hX' (hC' hy)
      rw [hY₁d] at this
      exact mem_filter.mp this
  obtain ⟨μ, hμ⟩ : ∃ μ, H₀.card = μ + q := ⟨H₀.card - q, by omega⟩
  rw [hμ] at hcount hsum hh h0
  have e1 : μ + q - q = μ := by omega
  rw [e1] at hcount
  have hHa := s.Ha_card a
  refine final_count (N := (D \ K).card) (u := (Ha E D H q a).card) hq ha3 (by omega) (by exact_mod_cast hN) ?_ (by omega)
    ?_ hY₁ hcount
  · have h1 : (((D \ K).card * μ : ℕ) : ℤ) ≤ ((μ + q) * (μ + q - 1) : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast at hsum ⊢
      linarith [show ((μ : ℤ) + q) * ((D \ K).card - (μ + q) + 1)
        = (D \ K).card * μ + q * (D \ K).card - (μ + q) * (μ + q - 1) by ring]
    exact_mod_cast h1
  · have h1 : (((Ha E D H q a).card : ℤ)) * ((D \ K).card + 1) ≤ q * (D \ K).card + (Ha E D H q a).card * (q + a) := by
      linarith [show ((Ha E D H q a).card : ℤ) * (((D \ K).card : ℤ) + 1 - q - a)
        = (Ha E D H q a).card * ((D \ K).card + 1) - (Ha E D H q a).card * (q + a) by ring]
    exact_mod_cast h1

theorem CE.false (h : CE κ g E A D) : False := by
  obtain ⟨p, q, vX, vY, H, K, s⟩ := h.exists_split
  obtain ⟨f, f', hpm⟩ := h.exists_pm
  have h1 := s.finish (s.coverable hpm).covB (s.flip.coverable hpm.flip).covB
  have h2 := s.hpq
  rcases Nat.lt_or_ge (B E H (D \ K)) (q + 2) with h3 | h3
  · exact s.flip.false hpm.flip (by omega)
  · exact s.false hpm h3

/-! ### The bound for bipartite graphs -/

/-- the case `k = 2` -/
theorem two_le (hB : 2 ≤ B E A D) : D.card + 1 ≤ edges E A D + A.card := by
  classical
  by_contra hlt
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = D.filter fun y => dg (tr E) A y = 0 := ⟨_, rfl⟩
  have h1 : (D.filter fun y => ¬ dg (tr E) A y = 0).card ≤ edges E A D := by
    rw [← sum_tr]
    calc _ = ∑ y ∈ D.filter (fun y => ¬ dg (tr E) A y = 0), 1 := by simp
      _ ≤ ∑ y ∈ D.filter (fun y => ¬ dg (tr E) A y = 0), dg (tr E) A y :=
          sum_le_sum fun y hy => Nat.one_le_iff_ne_zero.mpr (mem_filter.mp hy).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have h2 := card_filter_add_card_filter_not (s := D) (fun y => dg (tr E) A y = 0)
  rw [← hQ] at h2
  have h3 : Cov E A Q 1 := Cov.single (by omega) fun x hx y hy => by
    rw [hQ] at hy
    exact dg_eq_zero (mem_filter.mp hy).2 x hx
  have h4 : Q ⊆ D := by rw [hQ]; exact filter_subset _ _
  have h5 : Cov E A D 1 := h3.mono subset_rfl h4 le_rfl
  have := B_le h5
  omega

theorem F2_even (m n k : ℤ) : ∃ c, F2 m n k = 2 * c := by
  obtain ⟨c, hc⟩ := Int.even_mul_pred_self (k - 1)
  refine ⟨(k - 1) * n - c - m + 1, ?_⟩
  unfold F2
  rw [show k - 2 = k - 1 - 1 by ring, hc]; ring

/-- A bipartite graph with `m ≤ n` rows and `n` columns whose rows can be covered by balanced
independent classes, but not by fewer than `k` of them, has at least
`(k-1)n - (k-1)(k-2)/2 - m + 1` edges. -/
theorem oneside (E : Rel) (A D : Finset ℕ) (k : ℕ) (hmn : A.card ≤ D.card) (hfi : Fi E A D) (hk : k ≤ B E A D) :
    F2 A.card D.card k ≤ 2 * edges E A D := by
  suffices h : ∀ k s e : ℕ, ∀ (E : Rel) (A D : Finset ℕ), A.card + D.card = s → edges E A D = e →
      A.card ≤ D.card → Fi E A D → k ≤ B E A D → F2 A.card D.card k ≤ 2 * edges E A D from
    h k _ _ E A D rfl rfl hmn hfi hk
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih1 =>
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih2 =>
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih3 =>
  intro E A D hs he hmn hfi hk
  have hBc := hfi.B_le_card
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | hk3
  · unfold F2; push_cast; omega
  · unfold F2; push_cast; omega
  · have := two_le hk
    unfold F2; push_cast; omega
  · obtain ⟨κ, rfl⟩ : ∃ κ, k = κ + 2 := ⟨k - 2, by omega⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨c, hc⟩ := F2_even A.card D.card ((κ + 2 : ℕ) : ℤ)
    refine CE.false (κ := κ) (g := (c - 1 - edges E A D).toNat) (E := E) (A := A) (D := D)
      ⟨by omega, hmn, hfi, hk, ?_, ?_⟩
    · have h1 : (((c - 1 - edges E A D).toNat : ℕ) : ℤ) = c - 1 - edges E A D := Int.toNat_of_nonneg (by omega)
      push_cast at hc h1 ⊢
      rw [h1, hc]; ring
    · intro E' A' D' k' h1 h2 h3 h4
      rcases h4 with h4 | ⟨rfl, h4 | ⟨h4, h5⟩⟩
      · exact ih1 k' h4 _ _ E' A' D' rfl rfl h1 h2 h3
      · exact ih2 _ (by omega) _ E' A' D' rfl rfl h1 h2 h3
      · exact ih3 _ (by omega) E' A' D' (by omega) rfl h1 h2 h3

end BCGConjecture
