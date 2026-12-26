module

public import Umeyama1988.Defs
public import Umeyama1988.Basic.Matrix.Unitary

/-! # Permutation matrices and the two criteria

The entries of the products with the permutation matrix `P` of a matching `Φ`, over `ℝ` or `ℂ`: the
criterion `‖P A Pᵀ - B‖²` and the trace `tr(Pᵀ Ū_H Ū_Gᵀ)` as sums over the nodes. -/

@[expose] public section

namespace Umeyama1988

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {A B UG UH : Matrix (Fin n) (Fin n) 𝕜}
  {Φ Ψ σ : Equiv.Perm (Fin n)}

@[simp]
theorem permutationMatrix_mul_apply (Φ : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) 𝕜)
    (i j : Fin n) : (permutationMatrix 𝕜 Φ * A) i j = A (Φ.symm i) j := by
  simp [permutationMatrix, Matrix.mul_apply, ← Equiv.symm_apply_eq]

@[simp]
theorem mul_transpose_permutationMatrix_apply (Φ : Equiv.Perm (Fin n))
    (A : Matrix (Fin n) (Fin n) 𝕜) (i j : Fin n) :
    (A * (permutationMatrix 𝕜 Φ)ᵀ) i j = A i (Φ.symm j) := by
  simp [permutationMatrix, Matrix.mul_apply, ← Equiv.symm_apply_eq]

theorem conjTranspose_permutationMatrix (Φ : Equiv.Perm (Fin n)) :
    (permutationMatrix 𝕜 Φ)ᴴ = (permutationMatrix 𝕜 Φ)ᵀ := by
  ext i j
  by_cases h : j = Φ i <;> simp [permutationMatrix, h]

/-- **Section III** (`sec3:orthogonal`): a permutation matrix is orthogonal, or unitary over `ℂ`. -/
theorem permutationMatrix_mem_unitaryGroup (Φ : Equiv.Perm (Fin n)) :
    permutationMatrix 𝕜 Φ ∈ unitaryGroup (Fin n) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permutationMatrix]
  ext i j
  rw [mul_transpose_permutationMatrix_apply]
  simp [permutationMatrix, Matrix.one_apply]

/-- `∑ᵢ ∑ⱼ |A(i, j) - B(Φ(i), Φ(j))|²`: the criterion of the matching `Φ`, for two matrices over `ℝ` or
`ℂ`. -/
def matrixCriterion (A B : Matrix (Fin n) (Fin n) 𝕜) (Φ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ j, ‖A i j - B (Φ i) (Φ j)‖ ^ 2

theorem matrixCriterion_nonneg (A B : Matrix (Fin n) (Fin n) 𝕜) (Φ : Equiv.Perm (Fin n)) :
    0 ≤ matrixCriterion A B Φ := by
  unfold matrixCriterion
  positivity

/-- `‖P A Pᵀ - B‖²` is the criterion of the matching. -/
theorem norm_conj_permutationMatrix_sub_sq (A B : Matrix (Fin n) (Fin n) 𝕜)
    (Φ : Equiv.Perm (Fin n)) :
    ‖permutationMatrix 𝕜 Φ * A * (permutationMatrix 𝕜 Φ)ᵀ - B‖ ^ 2 = matrixCriterion A B Φ := by
  rw [frobenius_norm_sq, matrixCriterion, ← Equiv.sum_comp Φ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp Φ]
  simp [Matrix.sub_apply]

theorem matrixCriterion_eq_zero_iff :
    matrixCriterion A B Φ = 0 ↔ ∀ i j, B (Φ i) (Φ j) = A i j := by
  rw [matrixCriterion, Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun i => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun j => ?_
  rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, eq_comm]

theorem matrixCriterion_eq_zero_iff_conj :
    matrixCriterion A B Φ = 0 ↔ permutationMatrix 𝕜 Φ * A * (permutationMatrix 𝕜 Φ)ᵀ = B := by
  rw [← norm_conj_permutationMatrix_sub_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- The matching `Φ ∘ σ`, where `σ` is an automorphism of `A`, has the criterion of `Φ`. -/
theorem matrixCriterion_mul_of_eq_zero (hσ : matrixCriterion A A σ = 0) :
    matrixCriterion A B (Φ * σ) = matrixCriterion A B Φ := by
  rw [matrixCriterion_eq_zero_iff] at hσ
  unfold matrixCriterion
  rw [← Equiv.sum_comp σ fun i => ∑ j, ‖A i j - B (Φ i) (Φ j)‖ ^ 2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ fun j => ‖A (σ i) j - B (Φ (σ i)) (Φ j)‖ ^ 2]
  simp [hσ]

/-- `tr(Pᵀ X) = ∑ⱼ X(Φ(j), j)`. -/
theorem trace_transpose_permutationMatrix_mul (Φ : Equiv.Perm (Fin n))
    (X : Matrix (Fin n) (Fin n) 𝕜) : trace ((permutationMatrix 𝕜 Φ)ᵀ * X) = ∑ j, X (Φ j) j := by
  simp [trace, permutationMatrix, Matrix.mul_apply]

/-- `tr(Pᵀ Ū_H Ū_Gᵀ)` is the sum over the nodes `j` of `G` of the scalar products of the row `j` of `Ū_G`
and the row `Φ(j)` of `Ū_H`. -/
theorem matchingTrace_eq (UG UH : Matrix (Fin n) (Fin n) 𝕜) (Φ : Equiv.Perm (Fin n)) :
    matchingTrace UG UH Φ = ∑ j, ∑ k, ‖UH (Φ j) k‖ * ‖UG j k‖ := by
  have h := trace_transpose_permutationMatrix_mul (𝕜 := ℝ) Φ (absMatrix UH * (absMatrix UG)ᵀ)
  rw [matchingTrace, h]
  simp [absMatrix, Matrix.mul_apply]

/-- **An assignment problem** (`sec3:assignment`): the maximization of `tr(Pᵀ Ū_H Ū_Gᵀ)` over the
permutation matrices is the assignment problem for the matrix `Ū_H Ū_Gᵀ`. Its solution `σ = Φ⁻¹` sends the
nodes of `H` to those of `G`, as the permutation `π` of Equation (17). -/
theorem assignment (UG UH : Matrix (Fin n) (Fin n) 𝕜) (Φ : Equiv.Perm (Fin n)) :
    IsMethodOutput UG UH Φ ↔ IsMaximumAssignment (absMatrix UH * (absMatrix UG)ᵀ) Φ.symm := by
  have key : ∀ Ψ : Equiv.Perm (Fin n), matchingTrace UG UH Ψ =
      ∑ i, (absMatrix UH * (absMatrix UG)ᵀ) i (Ψ.symm i) := fun Ψ => by
    have h := trace_transpose_permutationMatrix_mul (𝕜 := ℝ) Ψ (absMatrix UH * (absMatrix UG)ᵀ)
    rw [matchingTrace, h, ← Equiv.sum_comp Ψ fun i =>
      (absMatrix UH * (absMatrix UG)ᵀ) i (Ψ.symm i)]
    simp
  unfold IsMethodOutput IsMaximumAssignment
  refine ⟨fun h τ => ?_, fun h Ψ => ?_⟩
  · have := h τ.symm
    rwa [key, key, Equiv.symm_symm] at this
  · rw [key, key]
    exact h Ψ.symm

end Umeyama1988
