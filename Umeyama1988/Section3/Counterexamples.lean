module

public import Umeyama1988.Section3.Undirected
public import Umeyama1988.Spectral.Orbits

/-! # Section III: where the method fails

The path on four nodes, matched with itself, refutes the conclusion that the paper draws from
Equation (24); the cycle on four nodes, slightly perturbed, refutes for the method its remark that
small perturbations do not affect the result of the matching. -/

@[expose] public section

namespace Umeyama1988

open Matrix

/-- The path on `n` nodes, with weights `0` and `1`. -/
def pathGraph (n : ℕ) : WeightedGraph n where
  weight := pathMatrix ℝ n
  nonneg i j := by
    simp only [pathMatrix, Matrix.of_apply]
    split_ifs <;> norm_num

/-- **The conclusion after Equation (24)** (`sec3:method-counterexample`): "when `G` and `H` are
isomorphic, the optimum permutation matrix can be obtained as a permutation matrix `P` which maximizes
`tr(Pᵀ Ū_H Ū_Gᵀ)`". A matrix that maximizes the trace need not be optimum, for a graph `G` without node
weights whose weights are `0` and `1`, the path on four nodes, and `H = G`: its adjacency matrix has
distinct eigenvalues, and a matching with `J = 8` maximizes the trace, whichever eigendecompositions
are used. The matching exchanges the two ends of the path and fixes the two other nodes. -/
theorem path_counterexample : ∃ G : WeightedGraph 4, G.IsUndirected ∧ G.ArcsOnly ∧
    (∀ i j, G.weight i j = 1 ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∧
    (∀ i j, G.weight i j = 0 ∨ G.weight i j = 1) ∧
    (∃ U α, IsEigendecomposition G.adjacency U α) ∧
    ∃ Φ : Equiv.Perm (Fin 4), criterion G G Φ = 8 ∧ ¬ IsOptimum G G Φ ∧
      ∀ U α U' α', IsEigendecomposition G.adjacency U α → IsEigendecomposition G.adjacency U' α' →
        IsMethodOutput U U' Φ := by
  have hw : ∀ i j, (pathGraph 4).weight i j =
      if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0 := fun _ _ => rfl
  have hJ : criterion (pathGraph 4) (pathGraph 4) (Equiv.swap 0 3) = 8 := by
    simp [criterion, hw, Fin.sum_univ_four, Equiv.swap_apply_def]
    norm_num
  refine ⟨pathGraph 4, fun i j => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_,
    exists_isEigendecomposition_pathMatrix, Equiv.swap 0 3, hJ, fun h => ?_, ?_⟩
  · simp only [hw, or_comm]
  · simp [hw]
  · rw [hw]; split_ifs with h <;> simp [h]
  · rw [hw]; split_ifs <;> simp
  · have h1 := h 1
    have h2 : criterion (pathGraph 4) (pathGraph 4) 1 = 0 := criterion_eq_zero_iff.2 fun _ _ => rfl
    rw [hJ, h2] at h1
    norm_num at h1
  · intro U α U' α' hU hU'
    have h1 : matrixCriterion (pathGraph 4).adjacency (pathGraph 4).adjacency 1 = 0 :=
      matrixCriterion_eq_zero_iff.2 fun _ _ => rfl
    have hrev : matrixCriterion (pathGraph 4).adjacency (pathGraph 4).adjacency Fin.revPerm = 0 := by
      rw [← criterion_eq_matrixCriterion, criterion_eq_zero_iff]
      intro i j
      simp only [hw, Fin.revPerm_apply, Fin.val_rev]
      congr 1
      apply propext
      omega
    refine isMethodOutput_of_orbit hU hU' fun j => ?_
    fin_cases j
    · exact ⟨Fin.revPerm, hrev, by decide⟩
    · exact ⟨1, h1, by decide⟩
    · exact ⟨1, h1, by decide⟩
    · exact ⟨Fin.revPerm, hrev, by decide⟩

/-- The complete graph on four nodes whose three perfect matchings have the weights `1`, `1 + e` and
`e`. For `e = 0` it is a cycle. -/
def squareGraph (e : ℝ) (he : 0 ≤ e) : WeightedGraph 4 where
  weight := !![0, 1, 1 + e, e; 1, 0, e, 1 + e; 1 + e, e, 0, 1; e, 1 + e, 1, 0]
  nonneg i j := by
    fin_cases i <;> fin_cases j <;> simp <;> positivity

/-- All the entries of the matrix of eigenvectors have the absolute value `1/2`. -/
theorem isEigendecomposition_squareGraph {e : ℝ} (he : 0 < e) (he1 : e < 1) :
    IsEigendecomposition (squareGraph e he.le).adjacency
      !![1 / 2, 1 / 2, 1 / 2, 1 / 2; 1 / 2, -1 / 2, 1 / 2, -1 / 2;
        1 / 2, 1 / 2, -1 / 2, -1 / 2; 1 / 2, -1 / 2, -1 / 2, 1 / 2]
      ![2 + 2 * e, 0, -2 * e, -2] where
  unitary := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  strictAnti := by
    rw [Fin.strictAnti_iff_succ_lt]
    intro i
    fin_cases i <;> simp <;> linarith
  eq := by
    have hw : (squareGraph e he.le).adjacency =
        !![0, 1, 1 + e, e; 1, 0, e, 1 + e; 1 + e, e, 0, 1; e, 1 + e, 1, 0] := rfl
    rw [hw]
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **Small perturbations** (`sec3:small-perturbations-counterexample`): the paper says of the
perturbation that makes the eigenvalues distinct that "small perturbations will not effect the result
of matching". This is false of the matchings that the method returns: for the cycle `G` on four nodes
and `H = G`, some matching `Φ` that is not optimum maximizes the trace after arbitrarily small
perturbations that make the eigenvalues distinct. Such a `Φ` is not optimum for the perturbed graphs
either (`small_perturbations`): what fails for them is the condition of `method_correct`. -/
theorem perturbation_counterexample : ∃ G : WeightedGraph 4, G.IsUndirected ∧ G.ArcsOnly ∧
    (∀ i j, G.weight i j = 0 ∨ G.weight i j = 1) ∧
    ∃ Φ : Equiv.Perm (Fin 4), ¬ IsOptimum G G Φ ∧ ∀ ε > 0, ∃ G' : WeightedGraph 4,
      G'.IsUndirected ∧ G'.ArcsOnly ∧ (∀ i j, |G'.weight i j - G.weight i j| < ε) ∧
      (∃ U α, IsEigendecomposition G'.adjacency U α) ∧
      ∀ U α U' α', IsEigendecomposition G'.adjacency U α → IsEigendecomposition G'.adjacency U' α' →
        IsMethodOutput U U' Φ := by
  refine ⟨squareGraph 0 le_rfl, fun i j => ?_, fun i => ?_, fun i j => ?_, Equiv.swap 0 1,
    fun h => ?_, fun ε hε => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [squareGraph]
  · fin_cases i <;> simp [squareGraph]
  · fin_cases i <;> fin_cases j <;> simp [squareGraph]
  · have h1 := h 1
    have h2 : criterion (squareGraph 0 le_rfl) (squareGraph 0 le_rfl) 1 = 0 :=
      criterion_eq_zero_iff.2 fun _ _ => rfl
    have h3 : criterion (squareGraph 0 le_rfl) (squareGraph 0 le_rfl) (Equiv.swap 0 1) = 8 := by
      simp [criterion, squareGraph, Fin.sum_univ_four, Equiv.swap_apply_def]
      norm_num
    rw [h3, h2] at h1
    norm_num at h1
  · set e := min ε 1 / 2 with he
    have he0 : 0 < e := by positivity
    have hm : 0 < min ε 1 := by positivity
    have he1 : e < 1 := by linarith [min_le_right ε 1]
    have heε : e < ε := by linarith [min_le_left ε 1]
    refine ⟨squareGraph e he0.le, fun i j => ?_, fun i => ?_, fun i j => ?_,
      ⟨_, _, isEigendecomposition_squareGraph he0 he1⟩, fun U α U' α' hU hU' => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [squareGraph]
    · fin_cases i <;> simp [squareGraph]
    · fin_cases i <;> fin_cases j <;> simp [squareGraph, abs_of_pos he0, hε, heε]
    · have h1 : matrixCriterion (squareGraph e he0.le).adjacency (squareGraph e he0.le).adjacency 1
          = 0 := matrixCriterion_eq_zero_iff.2 fun _ _ => rfl
      have h2 : ∀ j k, ‖U j k‖ = 1 / 2 := fun j k => by
        have h3 := norm_apply_eq_of_eq_zero (isEigendecomposition_squareGraph he0 he1) hU h1 j k
        rw [Equiv.Perm.one_apply] at h3
        rw [h3]
        fin_cases j <;> fin_cases k <;> simp
      exact isMethodOutput_of_rows hU hU' fun j k => by rw [h2, h2]

end Umeyama1988
