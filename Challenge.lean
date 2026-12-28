module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Notation
public import Mathlib.Order.Monotone.Defs

/-!
# Conjecture 1.2 of Brualdi, Cao and Goldwasser

R. A. Brualdi, L. Cao, J. L. Goldwasser, *Permutation forcing (0,1)-matrices*,
Australas. J. Combin. 95(2) (2026), 201-213, Conjecture 1.2.

An `n × n` (0,1)-matrix is a function `A : Fin n → Fin n → Bool`, where `true` is 1 and `false` is 0.
It has nonzero permanent if some permutation `σ` satisfies `A i (σ i) = true` for all `i`.
It is `12⋯k`-permutation forcing if every such `σ` has an increasing subsequence of length `k`,
that is, there are positions `p 0 < ⋯ < p (k-1)` with `σ (p 0) < ⋯ < σ (p (k-1))`.
-/

public section

/-- Let `2 ≤ k ≤ n`. Every `n × n` `12⋯k`-permutation forcing (0,1)-matrix with nonzero permanent has at
least `f(n,k) = n(k-2) - k(k-3)/2` zeros (Conjecture 1.2), and some such matrix has exactly `f(n,k)` zeros.
The formula is evaluated in the integers; `k(k-3)` is even. -/
theorem BCGConjecture.conjecture_1_2 (n k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) :
    (∀ A : Fin n → Fin n → Bool,
      (∃ σ : Equiv.Perm (Fin n), ∀ i, A i (σ i) = true) →
      (∀ σ : Equiv.Perm (Fin n), (∀ i, A i (σ i) = true) →
        ∃ p : Fin k → Fin n, StrictMono p ∧ StrictMono (σ ∘ p)) →
      (n : ℤ) * (k - 2) - (k : ℤ) * (k - 3) / 2 ≤
        ((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => A e.1 e.2 = false)).card) ∧
    ∃ A : Fin n → Fin n → Bool,
      (∃ σ : Equiv.Perm (Fin n), ∀ i, A i (σ i) = true) ∧
      (∀ σ : Equiv.Perm (Fin n), (∀ i, A i (σ i) = true) →
        ∃ p : Fin k → Fin n, StrictMono p ∧ StrictMono (σ ∘ p)) ∧
      (((Finset.univ : Finset (Fin n × Fin n)).filter (fun e => A e.1 e.2 = false)).card : ℤ) =
        (n : ℤ) * (k - 2) - (k : ℤ) * (k - 3) / 2 := by
  sorry
