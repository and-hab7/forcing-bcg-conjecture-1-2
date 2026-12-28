module

public import BCGConjecture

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
  obtain ⟨h, A, h1, h2⟩ := BCGConjecture.conjecture_1_2_aux n k hk hn
  exact ⟨fun A h1 h2 => h A ⟨h1, h2⟩, A, h1.1, h1.2, h2⟩
