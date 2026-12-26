module

public import Umeyama1988.Section2
public import Umeyama1988.Spectral.Certificate

/-! # The matchings of the examples

The computations that the two examples of the paper share: rational data given by integers, and the
optimum matching of two graphs with integral weights, found by comparing all the matchings. -/

@[expose] public section

namespace Umeyama1988

/-- An integral matrix, as a rational one. -/
def ofInt {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j => (M i j : ℚ)

/-- The matrix `M / 10¹²`. -/
def scaled {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℚ :=
  Matrix.of fun i j => (M i j : ℚ) / 10 ^ 12

/-- The vector `v / 10¹²`. -/
def scaledVec {n : ℕ} (v : Fin n → ℤ) : Fin n → ℚ := fun i => (v i : ℚ) / 10 ^ 12

/-- The matching of the undirected example: the nodes `1, 2, 3, 4` of `G` correspond to the nodes
`3, 4, 1, 2` of `H`. -/
def matchingUndirected : Equiv.Perm (Fin 4) :=
  ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩

/-- The matching of the directed example: the nodes `1, 2, 3, 4` of `G` correspond to the nodes
`1, 4, 2, 3` of `H`. -/
def matchingDirected : Equiv.Perm (Fin 4) :=
  ⟨![0, 3, 1, 2], ![0, 2, 3, 1], by decide, by decide⟩

theorem coe_eq_matchingUndirected_iff (Φ : Equiv.Perm (Fin 4)) :
    ⇑Φ = ![2, 3, 0, 1] ↔ Φ = matchingUndirected :=
  ⟨fun h => DFunLike.coe_injective h, fun h => h ▸ rfl⟩

theorem coe_eq_matchingDirected_iff (Φ : Equiv.Perm (Fin 4)) :
    ⇑Φ = ![0, 3, 1, 2] ↔ Φ = matchingDirected :=
  ⟨fun h => DFunLike.coe_injective h, fun h => h ▸ rfl⟩

/-- A table that agrees with an approximation agrees with the numbers approximated. -/
theorem abs_sub_table_le {x e d : ℝ} {y t : ℚ} (h : |x - y| ≤ e) (ht : ((|y - t| : ℚ) : ℝ) ≤ d - e) :
    |x - t| ≤ d := by
  push_cast at ht
  linarith [abs_sub_le x (y : ℝ) (t : ℝ)]

/-- A matching whose criterion is less than all the others is the only optimum one. -/
theorem isOptimum_iff_of_int {n : ℕ} {G H : WeightedGraph n} {M N : Matrix (Fin n) (Fin n) ℤ}
    (hG : ∀ i j, G.weight i j = M i j) (hH : ∀ i j, H.weight i j = N i j)
    {Φ₀ : Equiv.Perm (Fin n)}
    (h : ∀ Φ : Equiv.Perm (Fin n), Φ ≠ Φ₀ → ∑ i, ∑ j, (M i j - N (Φ₀ i) (Φ₀ j)) ^ 2 <
      ∑ i, ∑ j, (M i j - N (Φ i) (Φ j)) ^ 2) (Φ : Equiv.Perm (Fin n)) :
    IsOptimum G H Φ ↔ Φ = Φ₀ := by
  have key : ∀ Ψ, criterion G H Ψ = ((∑ i, ∑ j, (M i j - N (Ψ i) (Ψ j)) ^ 2 : ℤ) : ℝ) := fun Ψ => by
    push_cast
    simp only [criterion, hG, hH]
  constructor
  · intro h1
    by_contra h2
    have h3 := h1 Φ₀
    rw [key, key, Int.cast_le] at h3
    exact absurd h3 (not_le.2 (h Φ h2))
  · rintro rfl Ψ
    rw [key, key, Int.cast_le]
    by_cases h1 : Ψ = Φ
    · rw [h1]
    · exact (h Ψ h1).le

end Umeyama1988
