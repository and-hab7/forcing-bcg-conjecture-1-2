module

public import Mathlib

/-!
# Counting: double counting of independent sets, and estimates for binomial coefficients
-/

@[expose] public section

open Finset

namespace BCGConjecture

/-- double counting of pairs (vertex of `X`, `a`-subset of `Y` without neighbours of the vertex) -/
theorem double_count (R : ℕ → ℕ → Prop) (X Y : Finset ℕ) (r a s : ℕ)
    (h1 : ∀ x ∈ X, ∃ T ⊆ Y, r ≤ T.card ∧ ∀ y ∈ T, ¬ R x y)
    (h2 : ∀ C ⊆ Y, C.card = a → ∀ X' ⊆ X, (∀ x ∈ X', ∀ y ∈ C, ¬ R x y) → X'.card ≤ s) :
    X.card * r.choose a ≤ s * Y.card.choose a := by
  classical
  have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := powersetCard a Y)
    (fun x C => ∀ y ∈ C, ¬ R x y)
  have h3 : X.card * r.choose a ≤ ∑ x ∈ X, (bipartiteAbove (fun x C => ∀ y ∈ C, ¬ R x y) (powersetCard a Y) x).card := by
    rw [← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    obtain ⟨T, hT, hr, hTx⟩ := h1 x hx
    calc r.choose a ≤ T.card.choose a := Nat.choose_le_choose a hr
      _ = (powersetCard a T).card := (card_powersetCard a T).symm
      _ ≤ _ := card_le_card fun C hC => by
          obtain ⟨h4, h5⟩ := mem_powersetCard.mp hC
          exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h4.trans hT, h5⟩, fun y hy => hTx y (h4 hy)⟩
  have h4 : ∑ C ∈ powersetCard a Y, (bipartiteBelow (fun x C => ∀ y ∈ C, ¬ R x y) X C).card
      ≤ s * Y.card.choose a := by
    rw [← card_powersetCard a Y, mul_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun C hC => ?_
    obtain ⟨h5, h6⟩ := mem_powersetCard.mp hC
    exact h2 C h5 h6 _ (filter_subset _ _) fun x hx => (mem_filter.mp hx).2
  omega

/-- quotients of binomial coefficients, factor by factor -/
theorem choose_ratio (m z a : ℕ) (r s : ℕ → ℝ) (haz : a ≤ m) (hmz : m ≤ z) (hs : ∀ i < a, 0 ≤ s i)
    (h : ∀ i < a, ((z : ℝ) - i) * s i ≤ (m - i) * r i) :
    (z.choose a : ℝ) * ∏ i ∈ range a, s i ≤ m.choose a * ∏ i ∈ range a, r i := by
  have key : ∀ n : ℕ, a ≤ n → (n.choose a : ℝ) * a.factorial = ∏ i ∈ range a, ((n : ℝ) - i) := by
    intro n hn
    have h1 : (n.descFactorial a : ℝ) = ∏ i ∈ range a, ((n : ℝ) - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact prod_congr rfl fun i hi => by
        rw [Nat.cast_sub (by have := mem_range.mp hi; omega)]
    rw [← h1, Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  have hf : (0 : ℝ) < a.factorial := by exact_mod_cast a.factorial_pos
  refine le_of_mul_le_mul_right ?_ hf
  calc (z.choose a : ℝ) * (∏ i ∈ range a, s i) * a.factorial
      = ∏ i ∈ range a, (((z : ℝ) - i) * s i) := by
        rw [prod_mul_distrib, ← key z (haz.trans hmz)]; ring
    _ ≤ ∏ i ∈ range a, ((m - i) * r i) := by
        refine prod_le_prod₀ (fun i hi => ?_) fun i hi => h i (mem_range.mp hi)
        have hi := mem_range.mp hi
        have : (i : ℝ) ≤ z := by exact_mod_cast (by omega : i ≤ z)
        exact mul_nonneg (by linarith) (hs i hi)
    _ = (m.choose a : ℝ) * (∏ i ∈ range a, r i) * a.factorial := by
        rw [prod_mul_distrib, ← key m haz]; ring

/-- the same with one bound for all factors -/
theorem choose_ratio_const (m z a : ℕ) (u : ℝ) (hu : 0 ≤ u) (haz : a ≤ m) (hmz : m ≤ z)
    (h : ((z : ℝ) - a + 1) * u ≤ m - a + 1) : (z.choose a : ℝ) * u ^ a ≤ m.choose a := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  have hmz' : (m : ℝ) ≤ z := by exact_mod_cast hmz
  have haz' : (a : ℝ) ≤ m := by exact_mod_cast haz
  have hu1 : u ≤ 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have := choose_ratio m z a (fun _ => 1) (fun _ => u) haz hmz (fun _ _ => hu) (by
    intro i hi
    have : (i : ℝ) + 1 ≤ a := by exact_mod_cast hi
    nlinarith)
  simpa using this

/-- `(1 - 1/(a-c))^a` increases with `a` -/
theorem pow_step (c : ℝ) (hc : 0 ≤ c) (a : ℕ) (ha : 1 < (a : ℝ) - c) :
    (1 - 1 / ((a : ℝ) - c)) ^ a ≤ (1 - 1 / (((a + 1 : ℕ) : ℝ) - c)) ^ (a + 1) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (a : ℝ) - c := ⟨_, rfl⟩
  have h1 : ((a + 1 : ℕ) : ℝ) - c = θ + 1 := by push_cast; linarith
  rw [h1, ← hθ]
  rw [← hθ] at ha
  have hθ0 : 0 < θ := by linarith
  have h2 : 0 < θ ^ 2 - 1 := by nlinarith
  have e1 : 1 - 1 / (θ + 1) = (1 - 1 / θ) * (1 + 1 / (θ ^ 2 - 1)) := by
    have : θ ^ 2 - 1 ≠ 0 := h2.ne'
    have : θ + 1 ≠ 0 := by linarith
    field_simp
    ring
  have h3 : 0 ≤ 1 - 1 / θ := by
    rw [sub_nonneg, div_le_one hθ0]; linarith
  have h4 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / (θ ^ 2 - 1) by
    have : 0 < 1 / (θ ^ 2 - 1) := by positivity
    linarith) a
  have h5 : 1 ≤ (1 + a * (1 / (θ ^ 2 - 1))) * (1 - 1 / (θ + 1)) := by
    have e2 : (1 + a * (1 / (θ ^ 2 - 1))) * (1 - 1 / (θ + 1)) = (θ ^ 2 - 1 + a) * θ / ((θ ^ 2 - 1) * (θ + 1)) := by
      have : θ ^ 2 - 1 ≠ 0 := h2.ne'
      have : θ + 1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e2, le_div_iff₀ (by positivity)]
    have : θ ≤ a := by linarith
    nlinarith
  have h6 : 0 ≤ 1 - 1 / (θ + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  calc (1 - 1 / θ) ^ a = (1 - 1 / θ) ^ a * 1 := (mul_one _).symm
    _ ≤ (1 - 1 / θ) ^ a * ((1 + a * (1 / (θ ^ 2 - 1))) * (1 - 1 / (θ + 1))) :=
        mul_le_mul_of_nonneg_left h5 (pow_nonneg h3 a)
    _ ≤ (1 - 1 / θ) ^ a * ((1 + 1 / (θ ^ 2 - 1)) ^ a * (1 - 1 / (θ + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 h6) (pow_nonneg h3 a)
    _ = (1 - 1 / (θ + 1)) ^ (a + 1) := by rw [pow_succ, e1, mul_pow]; ring

theorem pow_mono (c : ℝ) (hc : 0 ≤ c) (a₀ : ℕ) (h0 : 1 < (a₀ : ℝ) - c) (a : ℕ) (ha : a₀ ≤ a) :
    (1 - 1 / ((a₀ : ℝ) - c)) ^ a₀ ≤ (1 - 1 / ((a : ℝ) - c)) ^ a := by
  induction a, ha using Nat.le_induction with
  | base => exact le_rfl
  | succ a ha ih =>
    refine ih.trans (pow_step c hc a ?_)
    have : (a₀ : ℝ) ≤ a := by exact_mod_cast ha
    linarith

/-! ### the counting step for a high row that misses high columns -/

section low

variable {p a z M K X : ℕ}

theorem low_K3 (hM : (5 : ℝ) * p + 13 ≤ 2 * M) (hK : (K : ℝ) * (M + 1 - p - 3) ≤ p * M) : 3 * (K : ℝ) ≤ 5 * p := by
  have hp : (0 : ℝ) ≤ p := by positivity
  by_contra hc
  push Not at hc
  have h1 : 5 * (p : ℝ) * (M + 1 - p - 3) < 3 * K * (M + 1 - p - 3) := mul_lt_mul_of_pos_right hc (by linarith)
  have h2 : 0 ≤ (p : ℝ) * (2 * M - 5 * p - 13) := mul_nonneg hp (by linarith)
  nlinarith

theorem low_K4 (ha : (4 : ℝ) ≤ a) (hM : (2 * (a : ℝ) - 1) * (p + 3) ≤ 2 * M + 2)
    (hK : (K : ℝ) * (M + 1 - p - a) ≤ p * M) : 2 * (K : ℝ) ≤ 3 * p := by
  have hp : (0 : ℝ) ≤ p := by positivity
  have hap : 4 * (p : ℝ) ≤ a * p := mul_le_mul_of_nonneg_right ha hp
  by_contra hc
  push Not at hc
  have h1 : 3 * (p : ℝ) * (M + 1 - p - a) < 2 * K * (M + 1 - p - a) := mul_lt_mul_of_pos_right hc (by linarith)
  have h2 : 0 ≤ (p : ℝ) * (M + 3 - 3 * p - 3 * a) := mul_nonneg hp (by linarith)
  nlinarith

theorem low_a3 (hz : 2 * p + 5 ≤ z) (hX : 5 * p + 39 ≤ 6 * X) (hc : X * (z - p).choose 3 ≤ 1 * z.choose 3) :
    False := by
  have hz' : 2 * (p : ℝ) + 5 ≤ z := by exact_mod_cast hz
  have hp : (0 : ℝ) ≤ p := by positivity
  have hm : ((z - p : ℕ) : ℝ) = z - p := by rw [Nat.cast_sub (by omega)]
  have h1 := choose_ratio (z - p) z 3 (fun i => 2 * p + 5 - i) (fun i => p + 5 - i) (by omega) (by omega)
    (fun i hi => by have : (i : ℝ) ≤ 3 := by exact_mod_cast hi.le
                    linarith)
    (fun i hi => by
      rw [hm]
      have h2 : 0 ≤ (p : ℝ) * (z - 2 * p - 5) := mul_nonneg hp (by linarith)
      linarith [show ((z : ℝ) - p - i) * (2 * p + 5 - i) - (z - i) * (p + 5 - i) = p * (z - 2 * p - 5) by ring])
  simp only [prod_range_succ, prod_range_zero, one_mul] at h1
  push_cast at h1
  have hpos : (0 : ℝ) < (z - p).choose 3 := by exact_mod_cast Nat.choose_pos (by omega)
  have hc' : (X : ℝ) * (z - p).choose 3 ≤ z.choose 3 := by rw [one_mul] at hc; exact_mod_cast hc
  have hX' : 5 * (p : ℝ) + 39 ≤ 6 * X := by exact_mod_cast hX
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((p : ℝ) + 5 - 0) * (p + 5 - 1) * (p + 5 - 2) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (2 * (p : ℝ) + 5 - 0) * (2 * p + 5 - 1) * (2 * p + 5 - 2) := ⟨_, rfl⟩
  have hTe : T = (p + 5) * (p + 4) * (p + 3) := by rw [hT]; ring
  have hTpos : 0 < T := by rw [hTe]; positivity
  rw [← hT, ← hW] at h1
  have h2 : (X : ℝ) * T * (z - p).choose 3 ≤ W * (z - p).choose 3 := by
    calc (X : ℝ) * T * (z - p).choose 3 = (X * (z - p).choose 3) * T := by ring
      _ ≤ z.choose 3 * T := mul_le_mul_of_nonneg_right hc' hTpos.le
      _ ≤ (z - p).choose 3 * W := h1
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right h2 hpos
  have h4 : (5 * (p : ℝ) + 39) * T ≤ 6 * W := by
    calc _ ≤ 6 * X * T := mul_le_mul_of_nonneg_right hX' hTpos.le
      _ = 6 * (X * T) := by ring
      _ ≤ 6 * W := by linarith
  rw [hTe, hW] at h4
  have h5 : (0 : ℝ) < 5 * p ^ 4 + 51 * p ^ 3 + 415 * p ^ 2 + 1569 * p + 1980 := by positivity
  linarith [show (5 * (p : ℝ) + 39) * ((p + 5) * (p + 4) * (p + 3))
    - 6 * ((2 * (p : ℝ) + 5 - 0) * (2 * p + 5 - 1) * (2 * p + 5 - 2))
    = 5 * p ^ 4 + 51 * p ^ 3 + 415 * p ^ 2 + 1569 * p + 1980 by ring]

theorem low_a4 (ha : 4 ≤ a) (hz : ((a : ℝ) - 1) * (p + 3) ≤ z + 3) (hX : 8 * (a : ℝ) - 9 ≤ 2 * X)
    (hc : X * (z - p).choose a ≤ (a - 2) * z.choose a) : False := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hp : (0 : ℝ) ≤ p := by positivity
  have hap : 4 * (p : ℝ) ≤ a * p := mul_le_mul_of_nonneg_right ha' hp
  have h0 : p + a ≤ z := by
    have : (p : ℝ) + a ≤ z := by linarith
    exact_mod_cast this
  have hm : ((z - p : ℕ) : ℝ) = z - p := by rw [Nat.cast_sub (by omega)]
  have h1 := choose_ratio_const (z - p) z a (1 - 1 / ((a : ℝ) - 1))
    (by rw [sub_nonneg, div_le_one (by linarith)]; linarith) (by omega) (by omega) (by
      rw [hm]
      have h2 : (p : ℝ) ≤ (z - a + 1) * (1 / (a - 1)) := by
        rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
      linarith)
  have hpos : (0 : ℝ) < z.choose a := by exact_mod_cast Nat.choose_pos (by omega)
  have hc' : (X : ℝ) * (z - p).choose a ≤ (a - 2) * z.choose a := by
    have h1 : ((a - 2 : ℕ) : ℝ) = a - 2 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h1]; exact_mod_cast hc
  have key : ∀ v : ℝ, v ≤ (1 - 1 / ((a : ℝ) - 1)) ^ a → (X : ℝ) * v ≤ a - 2 := by
    intro v hv
    have h2 : (X : ℝ) * v * z.choose a ≤ (a - 2) * z.choose a := by
      calc (X : ℝ) * v * z.choose a = X * (z.choose a * v) := by ring
        _ ≤ X * (z - p).choose a :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hv hpos.le).trans h1) (by positivity)
        _ ≤ _ := hc'
    exact le_of_mul_le_mul_right h2 hpos
  have ha3 : a = 4 ∨ a = 5 ∨ 6 ≤ a := by omega
  rcases ha3 with rfl | rfl | ha6
  · have := key (16 / 81) (by norm_num)
    push_cast at *; linarith
  · have := key (243 / 1024) (by norm_num)
    push_cast at *; linarith
  · have h2 := pow_mono 1 (by norm_num) 6 (by norm_num) a ha6
    have := key (1 / 4) (le_trans (by norm_num) h2)
    linarith

/-- the contradiction in this counting step -/
theorem low_count (ha : 3 ≤ a) (hz : ((a : ℝ) - 1) * (p + 3) ≤ z + 3) (hz3 : a = 3 → 2 * p + 5 ≤ z)
    (hM : (2 * (a : ℝ) - 1) * (p + 3) ≤ 2 * M + 2) (hK : (K : ℝ) * (M + 1 - p - a) ≤ p * M) (hX : M ≤ X + K)
    (hc : X * (z - p).choose a ≤ (a - 2) * z.choose a) : False := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hX' : (M : ℝ) ≤ X + K := by exact_mod_cast hX
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h1 : (a : ℝ) ≤ M := by push_cast at hM; linarith
    have h2 : (K : ℝ) ≤ 0 := by
      push_cast at hK
      by_contra hneg
      push Not at hneg
      have : 0 < (K : ℝ) * (M + 1 - 0 - a) := mul_pos hneg (by linarith)
      linarith
    have h3 : a ≤ X := by
      have : (a : ℝ) ≤ X := by linarith
      exact_mod_cast this
    have h4 : a ≤ z := by
      have : (a : ℝ) ≤ z := by push_cast at hz; linarith
      exact_mod_cast this
    have h5 : 0 < z.choose a := Nat.choose_pos h4
    have h6 := Nat.le_of_mul_le_mul_right (by simpa using hc) h5
    omega
  · have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rcases Nat.lt_or_ge a 4 with h | h
    · obtain rfl : a = 3 := by omega
      push_cast at hM hK
      have h1 := low_K3 (by linarith) hK
      refine low_a3 (hz3 rfl) ?_ hc
      have : 5 * (p : ℝ) + 39 ≤ 6 * X := by linarith
      exact_mod_cast this
    · have h4 : (4 : ℝ) ≤ a := by exact_mod_cast h
      have h1 := low_K4 h4 hM hK
      refine low_a4 h hz ?_ hc
      have h5 : 0 ≤ (2 * (a : ℝ) - 4) * (p - 1) := mul_nonneg (by linarith) (by linarith)
      linarith

end low

/-! ### the last counting step (`a ≥ 3`) -/

section final

variable {q a μ N y u : ℕ}

/-- lower bound for `y` -/
theorem y_bound (ha : 3 ≤ a) (hN : a * (q + 1) + 1 ≤ N) (hu : u * (N + 1) ≤ q * N + u * (q + a)) (hy : N ≤ y + u) :
    ((a : ℝ) * q + a + 1) * ((a - 2) * q + 2) ≤ y * ((a - 1) * q + 2) := by
  have ha' : (3 : ℝ) ≤ a := by exact_mod_cast ha
  have hq' : (0 : ℝ) ≤ q := by positivity
  have hN' : (a : ℝ) * (q + 1) + 1 ≤ N := by exact_mod_cast hN
  have hu' : (u : ℝ) * (N + 1) ≤ q * N + u * (q + a) := by exact_mod_cast hu
  have hy' : (N : ℝ) ≤ y + u := by exact_mod_cast hy
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = N + 1 - q - a := ⟨_, rfl⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℝ, w₀ = (a - 1) * q + 2 := ⟨_, rfl⟩
  have hw1 : w₀ ≤ w := by rw [hw, hw₀]; linarith
  have hw00 : 2 ≤ w₀ := by rw [hw₀]; nlinarith
  have hu2 : (u : ℝ) * w ≤ q * w + q * (q + a - 1) := by
    have : (N : ℝ) = w + (q + a - 1) := by rw [hw]; ring
    rw [this] at hu'
    nlinarith
  have hu3 : (u : ℝ) * w₀ ≤ q * w₀ + q * (q + a - 1) := by
    by_cases h : (u : ℝ) ≤ q
    · have : (u : ℝ) * w₀ ≤ q * w₀ := mul_le_mul_of_nonneg_right h (by linarith)
      have : (0 : ℝ) ≤ q * (q + a - 1) := mul_nonneg hq' (by linarith)
      linarith
    · push Not at h
      have : ((u : ℝ) - q) * w₀ ≤ (u - q) * w := mul_le_mul_of_nonneg_left hw1 (by linarith)
      linarith
  rw [← hw₀]
  have h5 : ((a : ℝ) * (q + 1) + 1) * w₀ ≤ (y + u) * w₀ :=
    mul_le_mul_of_nonneg_right (hN'.trans hy') (by linarith)
  have e : ((a : ℝ) * q + a + 1) * ((a - 2) * q + 2)
      = (a * (q + 1) + 1) * w₀ - (q * w₀ + q * (q + a - 1)) := by rw [hw₀]; ring
  rw [e]; linarith

/-- lower bound for `μ` when `a ≥ 4` -/
theorem mu_low (hq : 1 ≤ q) (ha : 4 ≤ a) (hμ : q + 4 ≤ μ) (hN : a * (q + 1) + 1 ≤ N)
    (hM : N * μ ≤ (μ + q) * (μ + q - 1)) : (a : ℝ) * q + a + 2 < μ + 3 * q := by
  have ha' : (4 : ℝ) ≤ a := by exact_mod_cast ha
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hμ' : (q : ℝ) + 4 ≤ μ := by exact_mod_cast hμ
  have hN' : (a : ℝ) * (q + 1) + 1 ≤ N := by exact_mod_cast hN
  have hM' : (N : ℝ) * μ ≤ (μ + q) * (μ + q - 1) := by
    have h1 : ((μ + q - 1 : ℕ) : ℝ) = μ + q - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h1]; exact_mod_cast hM
  by_contra hc
  push Not at hc
  have h1 : ((a : ℝ) * (q + 1) + 1) * μ ≤ (μ + q) * (μ + q - 1) :=
    (mul_le_mul_of_nonneg_right hN' (by linarith)).trans hM'
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (a - 3) * q + a + 2 := ⟨_, rfl⟩
  have h2 : (μ : ℝ) ≤ G := by rw [hG]; linarith
  have h3 : (0 : ℝ) ≤ (μ - (q + 4)) * (G - μ) := mul_nonneg (by linarith) (by linarith)
  have h4 : (G + q) * μ ≤ (μ : ℝ) ^ 2 + q * (q - 1) := by rw [hG]; nlinarith
  have h5 : (q : ℝ) < G := by rw [hG]; nlinarith
  nlinarith

theorem final_a3 (hq : 1 ≤ q) (hμ : q + 4 ≤ μ) (hy : ((3 : ℝ) * q + 3 + 1) * ((3 - 2) * q + 2) ≤ y * ((3 - 1) * q + 2))
    (hc : y * μ.choose 3 ≤ 2 * (μ + q).choose 3) : False := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hμ' : (q : ℝ) + 4 ≤ μ := by exact_mod_cast hμ
  have h1 := choose_ratio μ (μ + q) 3 (fun i => 2 * q + 4 - i) (fun i => q + 4 - i) (by omega) (by omega)
    (fun i hi => by have : (i : ℝ) ≤ 3 := by exact_mod_cast hi.le
                    linarith)
    (fun i hi => by have : (i : ℝ) ≤ 3 := by exact_mod_cast hi.le
                    push_cast; nlinarith)
  simp only [prod_range_succ, prod_range_zero, one_mul] at h1
  push_cast at h1
  have hc' : (y : ℝ) * μ.choose 3 ≤ 2 * (μ + q).choose 3 := by exact_mod_cast hc
  have hpos : (0 : ℝ) < μ.choose 3 := by exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((q : ℝ) + 4 - 0) * (q + 4 - 1) * (q + 4 - 2) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (2 * (q : ℝ) + 4 - 0) * (2 * q + 4 - 1) * (2 * q + 4 - 2) := ⟨_, rfl⟩
  have hTpos : 0 < T := by rw [hT]; have : (0 : ℝ) < q := by linarith
                           have h1 : (0 : ℝ) < q + 4 - 0 := by linarith
                           have h2 : (0 : ℝ) < q + 4 - 1 := by linarith
                           have h3 : (0 : ℝ) < q + 4 - 2 := by linarith
                           positivity
  rw [← hT, ← hW] at h1
  have h2 : (y : ℝ) * T * μ.choose 3 ≤ 2 * W * μ.choose 3 := by
    calc (y : ℝ) * T * μ.choose 3 = (y * μ.choose 3) * T := by ring
      _ ≤ (2 * (μ + q).choose 3) * T := mul_le_mul_of_nonneg_right hc' hTpos.le
      _ = 2 * ((μ + q).choose 3 * T) := by ring
      _ ≤ 2 * (μ.choose 3 * W) := by linarith
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right h2 hpos
  have h4 : ((3 : ℝ) * q + 3 + 1) * ((3 - 2) * q + 2) * T ≤ 2 * W * ((3 - 1) * q + 2) := by
    calc _ ≤ y * ((3 - 1) * q + 2) * T := mul_le_mul_of_nonneg_right hy hTpos.le
      _ = y * T * ((3 - 1) * q + 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by linarith)
  rw [hT, hW] at h4
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (q : ℝ) = r + 1 := ⟨q - 1, by ring⟩
  have hr0 : 0 ≤ r := by linarith
  rw [hr] at h4
  have : (0 : ℝ) < (r + 3) * (3 * r ^ 4 + 11 * r ^ 3 + 17 * r ^ 2 + 61 * r + 100) := by positivity
  nlinarith

theorem final_a4 (hq : 1 ≤ q) (hμ : q + 7 ≤ μ) (hy : ((4 : ℝ) * q + 4 + 1) * ((4 - 2) * q + 2) ≤ y * ((4 - 1) * q + 2))
    (hc : y * μ.choose 4 ≤ 3 * (μ + q).choose 4) : False := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hμ' : (q : ℝ) + 7 ≤ μ := by exact_mod_cast hμ
  have h1 := choose_ratio μ (μ + q) 4 (fun i => 2 * q + 7 - i) (fun i => q + 7 - i) (by omega) (by omega)
    (fun i hi => by have : (i : ℝ) ≤ 4 := by exact_mod_cast hi.le
                    linarith)
    (fun i hi => by have : (i : ℝ) ≤ 4 := by exact_mod_cast hi.le
                    push_cast; nlinarith)
  simp only [prod_range_succ, prod_range_zero, one_mul] at h1
  push_cast at h1
  have hc' : (y : ℝ) * μ.choose 4 ≤ 3 * (μ + q).choose 4 := by exact_mod_cast hc
  have hpos : (0 : ℝ) < μ.choose 4 := by exact_mod_cast Nat.choose_pos (by omega)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ((q : ℝ) + 7 - 0) * (q + 7 - 1) * (q + 7 - 2) * (q + 7 - 3) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (2 * (q : ℝ) + 7 - 0) * (2 * q + 7 - 1) * (2 * q + 7 - 2) * (2 * q + 7 - 3) := ⟨_, rfl⟩
  have hTpos : 0 < T := by
    rw [hT]
    have h1 : (0 : ℝ) < q + 7 - 0 := by linarith
    have h2 : (0 : ℝ) < q + 7 - 1 := by linarith
    have h3 : (0 : ℝ) < q + 7 - 2 := by linarith
    have h4 : (0 : ℝ) < q + 7 - 3 := by linarith
    positivity
  rw [← hT, ← hW] at h1
  have h2 : (y : ℝ) * T * μ.choose 4 ≤ 3 * W * μ.choose 4 := by
    calc (y : ℝ) * T * μ.choose 4 = (y * μ.choose 4) * T := by ring
      _ ≤ (3 * (μ + q).choose 4) * T := mul_le_mul_of_nonneg_right hc' hTpos.le
      _ = 3 * ((μ + q).choose 4 * T) := by ring
      _ ≤ 3 * (μ.choose 4 * W) := by linarith
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right h2 hpos
  have h4 : ((4 : ℝ) * q + 4 + 1) * ((4 - 2) * q + 2) * T ≤ 3 * W * ((4 - 1) * q + 2) := by
    calc _ ≤ y * ((4 - 1) * q + 2) * T := mul_le_mul_of_nonneg_right hy hTpos.le
      _ = y * T * ((4 - 1) * q + 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (by linarith)
  rw [hT, hW] at h4
  have : (0 : ℝ) < 8 * (q : ℝ) ^ 6 + 50 * q ^ 5 + 158 * q ^ 4 + 1046 * q ^ 3 + 4214 * q ^ 2 + 6284 * q + 3360 := by
    positivity
  nlinarith

/-- lower bounds for `q` and `μ` when `a ≥ 5` -/
theorem a5_mu (hq : 1 ≤ q) (ha : 5 ≤ a) (hμ : q + 4 ≤ μ) (hN : a * (q + 1) + 1 ≤ N)
    (hM : N * μ ≤ (μ + q) * (μ + q - 1)) (hh : μ + q + 1 ≤ a * (q + 1)) :
    3 ≤ q ∧ 2 * (((a : ℝ) - 2) * q + a + 2) - q + 1 < 2 * (μ : ℝ) := by
  have hlow := mu_low hq (by omega) hμ hN hM
  have ha' : (5 : ℝ) ≤ a := by exact_mod_cast ha
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hμ' : (q : ℝ) + 4 ≤ μ := by exact_mod_cast hμ
  have hN' : (a : ℝ) * (q + 1) + 1 ≤ N := by exact_mod_cast hN
  have hh' : (μ : ℝ) + q + 1 ≤ a * (q + 1) := by exact_mod_cast hh
  have hM' : (N : ℝ) * μ ≤ (μ + q) * (μ + q - 1) := by
    have h1 : ((μ + q - 1 : ℕ) : ℝ) = μ + q - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h1]; exact_mod_cast hM
  have h1 : ((a : ℝ) * (q + 1) + 1) * μ ≤ (μ + q) * (μ + q - 1) :=
    (mul_le_mul_of_nonneg_right hN' (by linarith)).trans hM'
  clear hN' hM' hN hM hh
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = μ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = a := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = q := ⟨_, rfl⟩
  simp only [← hm, ← hb, ← hr] at hlow ha' hq' hμ' hh' h1 ⊢
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (b - 2) * r + b + 2 - m := ⟨_, rfl⟩
  have h2 : d * m ≤ r * (r - 1) := by
    have : d * m = (b * (r + 1) + 1) * m - (m + r) * (m + r - 1) + r * (r - 1) := by rw [hd]; ring
    linarith
  have h3 : 3 - r ≤ d := by rw [hd]; linarith
  have hbr : 5 * r ≤ b * r := mul_le_mul_of_nonneg_right ha' (by linarith)
  have hμ2 : 2 * r < m := by linarith
  have hq3 : 3 ≤ q := by
    by_contra hlt
    have hr2 : r ≤ 2 := by rw [hr]; exact_mod_cast (by omega : q ≤ 2)
    have h5 : (3 - r) * m ≤ d * m := mul_le_mul_of_nonneg_right h3 (by linarith)
    have h6 : (3 - r) * (2 * r) < (3 - r) * m := mul_lt_mul_of_pos_left hμ2 (by linarith)
    nlinarith
  refine ⟨hq3, ?_⟩
  by_contra hle
  push Not at hle
  have h5 : (r - 1) / 2 ≤ d := by rw [hd]; linarith
  have h6 : (r - 1) / 2 * m ≤ d * m := mul_le_mul_of_nonneg_right h5 (by linarith)
  have hr3 : 3 ≤ r := by rw [hr]; exact_mod_cast hq3
  have h7 : (r - 1) / 2 * (2 * r) < (r - 1) / 2 * m := mul_lt_mul_of_pos_left hμ2 (by linarith)
  linarith [show (r - 1) / 2 * (2 * r) = r * (r - 1) by ring]

/-- lower bound for `y` when `a ≥ 5` -/
theorem a5_y (hq : 1 ≤ q) (ha : 5 ≤ a)
    (hy : ((a : ℝ) * q + a + 1) * ((a - 2) * q + 2) ≤ y * ((a - 1) * q + 2)) :
    (15 / 16 : ℝ) * (q + 1) * (a - 1) ≤ y := by
  have ha' : (5 : ℝ) ≤ a := by exact_mod_cast ha
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h5 : ((a : ℝ) - 2) * ((a - 1) * q + 2) ≤ (a - 1) * ((a - 2) * q + 2) := by nlinarith
  have h6 : ((a : ℝ) * q + a + 1) * ((a - 2) * ((a - 1) * q + 2)) ≤ (a - 1) * y * ((a - 1) * q + 2) := by
    calc _ ≤ ((a : ℝ) * q + a + 1) * ((a - 1) * ((a - 2) * q + 2)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = (a - 1) * (((a : ℝ) * q + a + 1) * ((a - 2) * q + 2)) := by ring
      _ ≤ (a - 1) * (y * ((a - 1) * q + 2)) := mul_le_mul_of_nonneg_left hy (by linarith)
      _ = _ := by ring
  have hw : (0 : ℝ) < (a - 1) * q + 2 := by nlinarith
  have h7 : ((a : ℝ) * q + a + 1) * (a - 2) ≤ (a - 1) * y :=
    le_of_mul_le_mul_right (by calc _ = ((a : ℝ) * q + a + 1) * ((a - 2) * ((a - 1) * q + 2)) := by ring
                                 _ ≤ _ := h6) hw
  have h9 : (15 / 16 : ℝ) * ((a - 1) * (a - 1)) ≤ a * (a - 2) := by nlinarith
  have h10 : (15 / 16 : ℝ) * ((a - 1) * (a - 1)) * (q + 1) ≤ a * (a - 2) * (q + 1) :=
    mul_le_mul_of_nonneg_right h9 (by linarith)
  have h11 : (a : ℝ) * (a - 2) * (q + 1) ≤ ((a : ℝ) * q + a + 1) * (a - 2) := by
    have : ((a : ℝ) * q + a + 1) * (a - 2) = a * (a - 2) * (q + 1) + (a - 2) := by ring
    linarith
  have h8 : (15 / 16 : ℝ) * (q + 1) * (a - 1) * (a - 1) ≤ y * (a - 1) := by
    calc _ = (15 / 16 : ℝ) * ((a - 1) * (a - 1)) * (q + 1) := by ring
      _ ≤ (a - 1) * y := (h10.trans h11).trans h7
      _ = _ := by ring
  exact le_of_mul_le_mul_right h8 (by linarith)

/-- lower bound for the quotient of the binomial coefficients when `a ≥ 5` -/
theorem a5_fac (hq : 3 ≤ q) (ha : 5 ≤ a)
    (h4 : 2 * (((a : ℝ) - 2) * q + a + 2) - q + 1 < 2 * (μ : ℝ)) (c : ℝ) (hc1 : c ≤ 3 / 2)
    (hc2 : (3 / 2 - c) * q ≤ 3) :
    ((μ + q).choose a : ℝ) * (1 - 1 / ((a : ℝ) - c)) ^ a ≤ μ.choose a := by
  have ha' : (5 : ℝ) ≤ a := by exact_mod_cast ha
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hbr : 5 * (q : ℝ) ≤ a * q := mul_le_mul_of_nonneg_right ha' (by linarith)
  have haμ : a ≤ μ := by
    have : (a : ℝ) ≤ μ := by linarith
    exact_mod_cast this
  refine choose_ratio_const μ (μ + q) a _ ?_ haμ (by omega) ?_
  · rw [sub_nonneg, div_le_one (by linarith)]; linarith
  · have h5 : ((a : ℝ) - c) * q ≤ μ + q - a + 1 := by linarith
    have h6 : (q : ℝ) ≤ (μ + q - a + 1) * (1 / (a - c)) := by
      rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
    push_cast
    linarith

theorem a5_concl (ha : 5 ≤ a) (hpos : (0 : ℝ) < (μ + q).choose a) (hy2 : (15 / 16 : ℝ) * (q + 1) * (a - 1) ≤ y)
    (hc' : (y : ℝ) * μ.choose a ≤ (a - 1) * (μ + q).choose a) (c v : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 3 / 2)
    (h6 : ((μ + q).choose a : ℝ) * (1 - 1 / ((a : ℝ) - c)) ^ a ≤ μ.choose a) (hv0 : 0 ≤ v)
    (hv : v ≤ (1 - 1 / ((5 : ℕ) - c)) ^ 5) (hv1 : 1 < 15 / 16 * ((q : ℝ) + 1) * v) : False := by
  have ha' : (5 : ℝ) ≤ a := by exact_mod_cast ha
  have h5 := pow_mono c hc0 5 (by push_cast; linarith) a ha
  have h7 : ((μ + q).choose a : ℝ) * v ≤ μ.choose a :=
    (mul_le_mul_of_nonneg_left (hv.trans h5) hpos.le).trans h6
  have h8 : (15 / 16 : ℝ) * (q + 1) * (a - 1) * ((μ + q).choose a * v) ≤ (a - 1) * (μ + q).choose a :=
    (mul_le_mul hy2 h7 (mul_nonneg hpos.le hv0) (by positivity)).trans hc'
  have h9 : (0 : ℝ) < (a - 1) * (μ + q).choose a := mul_pos (by linarith) hpos
  have h10 : ((a : ℝ) - 1) * (μ + q).choose a * 1 < (a - 1) * (μ + q).choose a * (15 / 16 * (q + 1) * v) :=
    mul_lt_mul_of_pos_left hv1 h9
  have h11 : ((a : ℝ) - 1) * (μ + q).choose a * (15 / 16 * (q + 1) * v)
      = (15 / 16 : ℝ) * (q + 1) * (a - 1) * ((μ + q).choose a * v) := by ring
  linarith

theorem final_a5 (hq : 1 ≤ q) (ha : 5 ≤ a) (hμ : q + 4 ≤ μ) (hN : a * (q + 1) + 1 ≤ N)
    (hM : N * μ ≤ (μ + q) * (μ + q - 1)) (hh : μ + q + 1 ≤ a * (q + 1))
    (hy : ((a : ℝ) * q + a + 1) * ((a - 2) * q + 2) ≤ y * ((a - 1) * q + 2))
    (hc : y * μ.choose a ≤ (a - 1) * (μ + q).choose a) : False := by
  obtain ⟨hq3, h4⟩ := a5_mu hq ha hμ hN hM hh
  have hy2 := a5_y hq ha hy
  have hfac := a5_fac hq3 ha h4
  have haμ : a ≤ μ + q := by
    have ha' : (5 : ℝ) ≤ a := by exact_mod_cast ha
    have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq3
    have hbr : 5 * (q : ℝ) ≤ a * q := mul_le_mul_of_nonneg_right ha' (by linarith)
    have : (a : ℝ) ≤ μ + q := by linarith
    exact_mod_cast this
  have hpos : (0 : ℝ) < (μ + q).choose a := by exact_mod_cast Nat.choose_pos haμ
  have hc' : (y : ℝ) * μ.choose a ≤ (a - 1) * (μ + q).choose a := by
    have h1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [← h1]; exact_mod_cast hc
  have hq5 : q = 3 ∨ q = 4 ∨ 5 ≤ q := by omega
  rcases hq5 with rfl | rfl | hq5
  · exact a5_concl ha hpos hy2 hc' (1 / 2) ((7 / 9) ^ 5) (by norm_num) (by norm_num)
      (hfac _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  · exact a5_concl ha hpos hy2 hc' (3 / 4) ((13 / 17) ^ 5) (by norm_num) (by norm_num)
      (hfac _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  · have hq5' : (5 : ℝ) ≤ q := by exact_mod_cast hq5
    exact a5_concl ha hpos hy2 hc' (3 / 2) ((5 / 7) ^ 5) (by norm_num) (by norm_num)
      (hfac _ (by norm_num) (by norm_num)) (by norm_num) (by norm_num) (by norm_num; linarith)

/-- the contradiction at the end of the proof -/
theorem final_count (hq : 1 ≤ q) (ha : 3 ≤ a) (hμ : q + 4 ≤ μ) (hN : a * (q + 1) + 1 ≤ N)
    (hM : N * μ ≤ (μ + q) * (μ + q - 1)) (hh : μ + q + 1 ≤ a * (q + 1))
    (hu : u * (N + 1) ≤ q * N + u * (q + a)) (hy : N ≤ y + u)
    (hc : y * μ.choose a ≤ (a - 1) * (μ + q).choose a) : False := by
  have h1 := y_bound ha hN hu hy
  have ha3 : a = 3 ∨ a = 4 ∨ 5 ≤ a := by omega
  rcases ha3 with rfl | rfl | ha5
  · exact final_a3 hq hμ (by exact_mod_cast h1) hc
  · refine final_a4 hq ?_ (by exact_mod_cast h1) hc
    have := mu_low hq (by omega) hμ hN hM
    have h2 : 4 * q + 4 + 2 < μ + 3 * q := by exact_mod_cast this
    omega
  · exact final_a5 hq ha5 hμ hN hM hh h1 hc

end final

end BCGConjecture
