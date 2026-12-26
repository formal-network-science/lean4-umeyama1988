module

public import Umeyama1988.PermutationMatrix
public import Mathlib.Combinatorics.SimpleGraph.Maps

/-! # Section II: the weighted graph matching problem

Equations (1) to (4), and the two remarks of the section: with binary weights the problem contains
the graph isomorphism problem, and weights of the nodes can be put on the diagonal of the adjacency
matrix. -/

@[expose] public section

namespace Umeyama1988

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {G H : WeightedGraph n} {Φ Ψ : Equiv.Perm (Fin n)}

/-- **Equation (1)** (`eq:1`): the adjacency matrix of an undirected graph is symmetric. -/
theorem equation1 : G.adjacency.IsSymm ↔ G.IsUndirected :=
  ⟨fun h i j => congrFun (congrFun h j) i, fun h => by ext i j; exact h j i⟩

theorem criterion_eq_matrixCriterion (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    criterion G H Φ = matrixCriterion G.adjacency H.adjacency Φ := by
  simp [criterion, matrixCriterion, WeightedGraph.adjacency]

/-- **Equation (3)** (`eq:3`): `J(Φ) = ‖P A_G Pᵀ - A_H‖²`. -/
theorem criterion_eq (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    criterion G H Φ =
      ‖permutationMatrix ℝ Φ * G.adjacency * (permutationMatrix ℝ Φ)ᵀ - H.adjacency‖ ^ 2 := by
  rw [norm_conj_permutationMatrix_sub_sq, criterion_eq_matrixCriterion]

theorem criterion_nonneg (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) : 0 ≤ criterion G H Φ := by
  unfold criterion
  positivity

theorem criterion_eq_zero_iff :
    criterion G H Φ = 0 ↔ ∀ i j, H.weight (Φ i) (Φ j) = G.weight i j := by
  rw [criterion_eq_matrixCriterion, matrixCriterion_eq_zero_iff]
  rfl

/-- **Equation (4)** (`eq:4`): the criterion of `Φ` is `0` if and only if `P A_G Pᵀ = A_H`, and so `G` and
`H` are isomorphic if and only if this holds for some permutation matrix `P`. -/
theorem equation4 (G H : WeightedGraph n) :
    (∀ Φ : Equiv.Perm (Fin n), criterion G H Φ = 0 ↔
      permutationMatrix ℝ Φ * G.adjacency * (permutationMatrix ℝ Φ)ᵀ = H.adjacency) ∧
    (Isomorphic G H ↔ ∃ Φ : Equiv.Perm (Fin n),
      permutationMatrix ℝ Φ * G.adjacency * (permutationMatrix ℝ Φ)ᵀ = H.adjacency) := by
  have h : ∀ Φ : Equiv.Perm (Fin n), criterion G H Φ = 0 ↔
      permutationMatrix ℝ Φ * G.adjacency * (permutationMatrix ℝ Φ)ᵀ = H.adjacency := fun Φ => by
    rw [criterion_eq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  exact ⟨h, exists_congr h⟩

/-- The optimum matchings of isomorphic graphs are the isomorphisms. -/
theorem isOptimum_iff (h : Isomorphic G H) : IsOptimum G H Φ ↔ criterion G H Φ = 0 := by
  obtain ⟨Φ₀, hΦ₀⟩ := h
  exact ⟨fun h => le_antisymm ((h Φ₀).trans hΦ₀.le) (criterion_nonneg _ _ _),
    fun h Ψ => h.le.trans (criterion_nonneg _ _ _)⟩

/-- The weighted graph of a simple graph: the weights are `0` and `1`. -/
def WeightedGraph.ofSimpleGraph (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : WeightedGraph n where
  weight i j := if G.Adj i j then 1 else 0
  nonneg i j := by split_ifs <;> norm_num

/-- **Graph isomorphism** (`sec2:graph-isomorphism`): with binary weights, the problem contains the
graph isomorphism problem. Two simple graphs are isomorphic if and only if the least value of the
criterion of their weighted graphs is `0`. -/
theorem isomorphic_ofSimpleGraph_iff (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    [DecidableRel H.Adj] :
    Isomorphic (WeightedGraph.ofSimpleGraph G) (WeightedGraph.ofSimpleGraph H) ↔
      Nonempty (G ≃g H) := by
  have key : ∀ (Φ : Equiv.Perm (Fin n)), criterion (WeightedGraph.ofSimpleGraph G)
      (WeightedGraph.ofSimpleGraph H) Φ = 0 ↔ ∀ i j, H.Adj (Φ i) (Φ j) ↔ G.Adj i j := fun Φ => by
    rw [criterion_eq_zero_iff]
    refine forall₂_congr fun i j => ?_
    by_cases h1 : G.Adj i j <;> by_cases h2 : H.Adj (Φ i) (Φ j) <;>
      simp [WeightedGraph.ofSimpleGraph, h1, h2]
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact ⟨⟨Φ, fun {i j} => (key Φ).1 hΦ i j⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.toEquiv, (key _).2 fun i j => e.map_rel_iff⟩

/-- **Weights of the nodes** (`sec2:node-weights`): with the weight of the node `i` as the entry `a_ii`,
the criterion is the sum of the squares of the differences of the weights of corresponding arcs and
of those of corresponding nodes. -/
theorem criterion_eq_arcs_add_nodes (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    criterion G H Φ =
      ∑ i, ∑ j ∈ Finset.univ.erase i, (G.weight i j - H.weight (Φ i) (Φ j)) ^ 2 +
        ∑ i, (G.weight i i - H.weight (Φ i) (Φ i)) ^ 2 := by
  rw [criterion, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

end Umeyama1988
