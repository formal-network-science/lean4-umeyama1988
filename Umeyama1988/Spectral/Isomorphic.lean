module

public import Umeyama1988.PermutationMatrix
public import Umeyama1988.Spectral.Minimum

/-! # Isomorphic graphs

Equations (14) to (24), over `ℝ` (Section III-A) or `ℂ` (Section IV-A): `A` and `B` have the
eigendecompositions `(U_A, α)` and `(U_B, β)`, and `P` is a permutation matrix with `P A Pᵀ = B`. Then
`P = U_B S U_A*`, and `P` maximizes `tr(Pᵀ Ū_B Ū_Aᵀ)`, with the value `n`. The other matrices that maximize it
are those of the matchings that preserve the rows of absolute values. -/

@[expose] public section

namespace Umeyama1988

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {A B UA UB Q : Matrix (Fin n) (Fin n) 𝕜} {α β : Fin n → ℝ}
  {s : Fin n → 𝕜} {Φ Ψ σ : Equiv.Perm (Fin n)}

namespace IsEigendecomposition

/-- If `Q A Q* = B`, then `A` and `B` have the same eigenvalues. -/
theorem eq_of_conj_eq (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β)
    (hQ : Q ∈ unitaryGroup (Fin n) 𝕜) (h : Q * A * Qᴴ = B) : α = β := by
  have h1 := hA.le_norm_conj_sub_sq hB hQ
  rw [h, sub_self, norm_zero, zero_pow two_ne_zero] at h1
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (α i - β i)).1
    (le_antisymm h1 (by positivity))
  funext i
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h2 i (Finset.mem_univ i)))

/-- **Equation (15)** (`eq:15`): if `Q A Q* = B`, then `Q U_A = U_B S`, since the eigenvectors of a
matrix with distinct eigenvalues are determined up to factors of absolute value `1`. -/
theorem equation15 (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β)
    (hQ : Q ∈ unitaryGroup (Fin n) 𝕜) (h : Q * A * Qᴴ = B) :
    ∃ s : Fin n → 𝕜, (∀ i, ‖s i‖ = 1) ∧ Q * UA = UB * diagonal s := by
  have hαβ := hA.eq_of_conj_eq hB hQ h
  subst hαβ
  have hA' := hA.conj hQ
  rw [h] at hA'
  set V := Q * UA with hV
  have hcomm : diagonal (fun i => (α i : 𝕜)) * (UBᴴ * V) =
      UBᴴ * V * diagonal (fun i => (α i : 𝕜)) := by
    have h1 : UBᴴ * B * V = diagonal (fun i => (α i : 𝕜)) * (UBᴴ * V) := by
      conv_lhs => rw [hB.eq]
      rw [Matrix.mul_assoc UB, ← Matrix.mul_assoc UBᴴ, hB.conjTranspose_mul, Matrix.one_mul,
        Matrix.mul_assoc]
    have h2 : UBᴴ * B * V = UBᴴ * V * diagonal (fun i => (α i : 𝕜)) := by
      conv_lhs => rw [hA'.eq]
      rw [Matrix.mul_assoc UBᴴ, Matrix.mul_assoc (V * _), hA'.conjTranspose_mul, Matrix.mul_one,
        Matrix.mul_assoc UBᴴ V]
    rw [← h1, h2]
  have hoff : ∀ i j, i ≠ j → (UBᴴ * V) i j = 0 := fun i j hij => by
    have h1 := congrFun (congrFun hcomm i) j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at h1
    have h2 : (UBᴴ * V) i j * ((α i : 𝕜) - (α j : 𝕜)) = 0 := by rw [mul_sub, h1, sub_self]
    refine (mul_eq_zero.1 h2).resolve_right ?_
    exact fun h3 => hij (hA.strictAnti.injective (RCLike.ofReal_injective (sub_eq_zero.1 h3)))
  have hdiag : UBᴴ * V = diagonal fun i => (UBᴴ * V) i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [diagonal_apply_ne _ hij, hoff i j hij]
  have hWu : UBᴴ * V ∈ unitaryGroup (Fin n) 𝕜 := mul_mem (Unitary.star_mem hB.unitary) hA'.unitary
  refine ⟨fun i => (UBᴴ * V) i i, fun i => ?_, ?_⟩
  · have h1 := sum_norm_sq_row_of_mem_unitaryGroup hWu i
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hoff i j hj.symm]) (by simp)] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  · rw [← hdiag, ← Matrix.mul_assoc, hB.mul_conjTranspose, Matrix.one_mul]

/-- **Equation (16)** (`eq:16`): if `Q A Q* = B`, then `Q = U_B S U_A*`. -/
theorem equation16 (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β)
    (hQ : Q ∈ unitaryGroup (Fin n) 𝕜) (h : Q * A * Qᴴ = B) :
    ∃ s : Fin n → 𝕜, (∀ i, ‖s i‖ = 1) ∧ Q = UB * diagonal s * UAᴴ := by
  obtain ⟨s, hs, h1⟩ := hA.equation15 hB hQ h
  exact ⟨s, hs, by rw [← h1, Matrix.mul_assoc, hA.mul_conjTranspose, Matrix.mul_one]⟩

end IsEigendecomposition

/-- **Equations (18) to (20)** (`eq:20`): `|tr(Pᵀ U_H S U_G*)| ≤ tr(Pᵀ Ū_H Ū_Gᵀ)`. -/
theorem equation20 (hs : ∀ i, ‖s i‖ = 1) (Φ : Equiv.Perm (Fin n)) :
    ‖trace ((permutationMatrix 𝕜 Φ)ᵀ * (UB * diagonal s * UAᴴ))‖ ≤ matchingTrace UA UB Φ := by
  rw [trace_transpose_permutationMatrix_mul, matchingTrace_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  simp [hs k]

/-- **Equation (21)** (`eq:21`): the elements `x_ij` of `Ū_H Ū_Gᵀ` satisfy `0 ≤ x_ij ≤ 1`, since they are
the scalar products of unit vectors with nonnegative components. -/
theorem equation21 (hA : UA ∈ unitaryGroup (Fin n) 𝕜) (hB : UB ∈ unitaryGroup (Fin n) 𝕜)
    (i j : Fin n) :
    0 ≤ (absMatrix UB * (absMatrix UA)ᵀ) i j ∧ (absMatrix UB * (absMatrix UA)ᵀ) i j ≤ 1 := by
  simp only [absMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  refine ⟨by positivity, ?_⟩
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖UB i k‖) fun k => ‖UA j k‖
  rw [sum_norm_sq_row_of_mem_unitaryGroup hA, sum_norm_sq_row_of_mem_unitaryGroup hB, one_mul] at h
  exact (sq_le_one_iff₀ (by positivity)).1 h

/-- **Equation (22)** (`eq:22`): `tr(Pᵀ Ū_H Ū_Gᵀ) ≤ n` for every permutation matrix `P`. -/
theorem equation22 (hA : UA ∈ unitaryGroup (Fin n) 𝕜) (hB : UB ∈ unitaryGroup (Fin n) 𝕜)
    (Φ : Equiv.Perm (Fin n)) : matchingTrace UA UB Φ ≤ n := by
  have h := trace_transpose_permutationMatrix_mul (𝕜 := ℝ) Φ (absMatrix UB * (absMatrix UA)ᵀ)
  rw [matchingTrace, h]
  refine (Finset.sum_le_sum fun j _ => (equation21 hA hB (Φ j) j).2).trans ?_
  simp

/-- **Equation (23)** (`eq:23`): `tr(Pᵀ U_H S U_G*) = tr(Pᵀ P) = n`. The transpose of `U_G` is missing in
the printed equation. -/
theorem equation23 (h : permutationMatrix 𝕜 Φ = UB * diagonal s * UAᴴ) :
    trace ((permutationMatrix 𝕜 Φ)ᵀ * (UB * diagonal s * UAᴴ)) = n := by
  rw [← h, ← conjTranspose_permutationMatrix, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.1 (permutationMatrix_mem_unitaryGroup Φ)]
  simp

/-- **Equation (24)** (`eq:24`): `tr(Pᵀ Ū_H Ū_Gᵀ) = n` for the matrix `P` of an isomorphism, from (20),
(22) and (23). The printed equation has `≤ n`. -/
theorem equation24 (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β)
    (h : matrixCriterion A B Φ = 0) : matchingTrace UA UB Φ = n := by
  rw [matrixCriterion_eq_zero_iff_conj, ← conjTranspose_permutationMatrix] at h
  obtain ⟨s, hs, h1⟩ := hA.equation16 hB (permutationMatrix_mem_unitaryGroup Φ) h
  refine le_antisymm (equation22 hA.unitary hB.unitary Φ) ?_
  have h2 := equation20 (UA := UA) (UB := UB) hs Φ
  rw [equation23 h1] at h2
  simpa using h2

/-- The matrix `P` of an isomorphism maximizes `tr(Pᵀ Ū_H Ū_Gᵀ)` (after Equation (24)). -/
theorem isMethodOutput_of_eq_zero (hA : IsEigendecomposition A UA α)
    (hB : IsEigendecomposition B UB β) (h : matrixCriterion A B Φ = 0) :
    IsMethodOutput UA UB Φ := fun Ψ => by
  rw [equation24 hA hB h]
  exact equation22 hA.unitary hB.unitary Ψ

/-- `∑ⱼ ∑ₖ (|U_H(Φ(j), k)| - |U_G(j, k)|)² = 2 (n - tr(Pᵀ Ū_H Ū_Gᵀ))`. -/
theorem sum_sub_sq_eq (hA : UA ∈ unitaryGroup (Fin n) 𝕜) (hB : UB ∈ unitaryGroup (Fin n) 𝕜)
    (Φ : Equiv.Perm (Fin n)) :
    ∑ j, ∑ k, (‖UB (Φ j) k‖ - ‖UA j k‖) ^ 2 = 2 * (n - matchingTrace UA UB Φ) := by
  have h : ∀ j, ∑ k, (‖UB (Φ j) k‖ - ‖UA j k‖) ^ 2 =
      2 - 2 * ∑ k, ‖UB (Φ j) k‖ * ‖UA j k‖ := fun j => by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      sum_norm_sq_row_of_mem_unitaryGroup hA, sum_norm_sq_row_of_mem_unitaryGroup hB, mul_assoc,
      ← Finset.mul_sum]
    ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, matchingTrace_eq]
  simp
  ring

/-- The trace has its greatest possible value `n` exactly when corresponding rows of `Ū_G` and `Ū_H`
are equal. -/
theorem matchingTrace_eq_iff (hA : UA ∈ unitaryGroup (Fin n) 𝕜) (hB : UB ∈ unitaryGroup (Fin n) 𝕜) :
    matchingTrace UA UB Φ = n ↔ ∀ j k, ‖UB (Φ j) k‖ = ‖UA j k‖ := by
  have h := sum_sub_sq_eq hA hB Φ
  constructor
  · intro h1 j k
    rw [h1, sub_self, mul_zero, Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity] at h
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1
      (h j (Finset.mem_univ j)) k (Finset.mem_univ k)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  · intro h1
    simp only [h1, sub_self, zero_pow two_ne_zero, Finset.sum_const_zero] at h
    linarith

/-- An automorphism preserves the rows of absolute values. -/
theorem norm_apply_eq_of_eq_zero (hA : IsEigendecomposition A UA α)
    (hB : IsEigendecomposition B UB β) (h : matrixCriterion A B Φ = 0) (j k : Fin n) :
    ‖UB (Φ j) k‖ = ‖UA j k‖ :=
  (matchingTrace_eq_iff hA.unitary hB.unitary).1 (equation24 hA hB h) j k

/-- For isomorphic graphs, the method returns the matchings that preserve the rows of absolute
values. -/
theorem isMethodOutput_iff_of_eq_zero (hA : IsEigendecomposition A UA α)
    (hB : IsEigendecomposition B UB β) (h : matrixCriterion A B Φ = 0) :
    IsMethodOutput UA UB Ψ ↔ ∀ j k, ‖UB (Ψ j) k‖ = ‖UA j k‖ := by
  rw [← matchingTrace_eq_iff hA.unitary hB.unitary]
  refine ⟨fun h1 => le_antisymm (equation22 hA.unitary hB.unitary Ψ) ?_, fun h1 Φ' => ?_⟩
  · rw [← equation24 hA hB h]
    exact h1 Φ
  · rw [h1]
    exact equation22 hA.unitary hB.unitary Φ'

/-- For isomorphic graphs, every matrix that maximizes the trace is that of an isomorphism if and
only if every permutation that preserves the rows of `Ū_G` is an automorphism. -/
theorem forall_isMethodOutput_iff (hA : IsEigendecomposition A UA α)
    (hB : IsEigendecomposition B UB β) (h : matrixCriterion A B Φ = 0) :
    (∀ Ψ, IsMethodOutput UA UB Ψ → matrixCriterion A B Ψ = 0) ↔
      ∀ σ : Equiv.Perm (Fin n), (∀ i k, ‖UA (σ i) k‖ = ‖UA i k‖) → matrixCriterion A A σ = 0 := by
  have hrow := norm_apply_eq_of_eq_zero hA hB h
  have h0 := matrixCriterion_eq_zero_iff.1 h
  constructor
  · intro h1 σ hσ
    have h2 := matrixCriterion_eq_zero_iff.1 (h1 (Φ * σ)
      ((isMethodOutput_iff_of_eq_zero hA hB h).2 fun j k => by
        rw [Equiv.Perm.mul_apply, hrow, hσ]))
    rw [matrixCriterion_eq_zero_iff]
    intro i j
    rw [← h2 i j, ← h0 (σ i) (σ j)]
    rfl
  · intro h1 Ψ hΨ
    rw [isMethodOutput_iff_of_eq_zero hA hB h] at hΨ
    have h2 := matrixCriterion_eq_zero_iff.1 (h1 (Φ⁻¹ * Ψ) fun i k => by
      rw [← hrow, ← hΨ i k]
      simp)
    rw [matrixCriterion_eq_zero_iff]
    intro i j
    rw [← h2 i j, ← h0]
    simp

end Umeyama1988
