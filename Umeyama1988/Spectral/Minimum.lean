module

public import Umeyama1988.Defs
public import Umeyama1988.External.HoffmanWielandt1953.Hermitian

/-! # The minimum over the unitary matrices

The arguments that Theorems 2 and 3 share, over `𝕜 = ℝ` or `𝕜 = ℂ`: for matrices `A` and `B` with
eigendecompositions `(U_A, α)` and `(U_B, β)`, the minimum of `‖Q A Q* - B‖²` over the unitary matrices
`Q` is `∑ᵢ (αᵢ - βᵢ)²`, attained exactly by the matrices `U_B S U_A*`, where `S` is a diagonal matrix of
numbers of absolute value `1`. -/

@[expose] public section

namespace Umeyama1988

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {A B UA UB Q : Matrix (Fin n) (Fin n) 𝕜} {α β : Fin n → ℝ}
  {s : Fin n → 𝕜}

/-- **Theorem 1** (`thm:1`), over `ℝ` or `ℂ`: if `A` and `B` are Hermitian matrices with eigenvalues
`α₁ ≥ … ≥ αₙ` and `β₁ ≥ … ≥ βₙ`, then `‖A - B‖² ≥ ∑ᵢ (αᵢ - βᵢ)²`. The paper cites it from Hoffman and
Wielandt. -/
theorem theorem1 (hA : A.IsHermitian) (hB : B.IsHermitian) (hα : Antitone α) (hβ : Antitone β)
    (hAα : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (α i : 𝕜)))
    (hBβ : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (β i : 𝕜))) :
    ∑ i, (α i - β i) ^ 2 ≤ ‖A - B‖ ^ 2 :=
  External.HoffmanWielandt1953.sum_sub_sq_le hA hB hα hβ hAα hBβ

/-- A sequence of `n` indices that is strictly increasing is the identity. -/
theorem eq_self_of_strictMono {f : Fin n → Fin n} (hf : StrictMono f) (k : Fin n) : f k = k := by
  have h : ∀ e : Fin n ≃o Fin n, e = OrderIso.refl _ := fun e => Subsingleton.elim _ _
  have hs : Function.Surjective f := Finite.surjective_of_injective hf.injective
  have := DFunLike.congr_fun (h (StrictMono.orderIsoOfSurjective f hf hs)) k
  simpa using this

/-- A diagonal matrix of numbers of absolute value `1` is unitary. -/
theorem diagonal_mem_unitaryGroup (hs : ∀ i, ‖s i‖ = 1) :
    diagonal s ∈ unitaryGroup (Fin n) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext i
  simp [RCLike.mul_conj, hs i]

namespace IsEigendecomposition

theorem mul_conjTranspose (h : IsEigendecomposition A UA α) : UA * UAᴴ = 1 :=
  mem_unitaryGroup_iff.1 h.unitary

theorem conjTranspose_mul (h : IsEigendecomposition A UA α) : UAᴴ * UA = 1 :=
  mem_unitaryGroup_iff'.1 h.unitary

theorem isHermitian (h : IsEigendecomposition A UA α) : A.IsHermitian := by
  have hd : (diagonal fun i => (α i : 𝕜))ᴴ = diagonal fun i => (α i : 𝕜) := by
    rw [diagonal_conjTranspose]
    congr 1
    funext i
    simp
  rw [IsHermitian, h.eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, conjTranspose_conjTranspose,
    hd, Matrix.mul_assoc]

/-- The numbers `α₁, …, αₙ` are the eigenvalues of `A`. -/
theorem charpoly_eq (h : IsEigendecomposition A UA α) :
    A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (α i : 𝕜)) := by
  rw [h.eq, charpoly_mul_comm, ← Matrix.mul_assoc, h.conjTranspose_mul, Matrix.one_mul,
    charpoly_diagonal]

/-- `Q A Q*` has the eigendecomposition `(Q U_A, α)`: its eigenvalues are those of `A`. -/
theorem conj (h : IsEigendecomposition A UA α) (hQ : Q ∈ unitaryGroup (Fin n) 𝕜) :
    IsEigendecomposition (Q * A * Qᴴ) (Q * UA) α where
  unitary := mul_mem hQ h.unitary
  strictAnti := h.strictAnti
  eq := by
    conv_lhs => rw [h.eq]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- The columns of `U` can be multiplied by numbers of absolute value `1`. -/
theorem mul_diagonal (h : IsEigendecomposition A UA α) (hs : ∀ i, ‖s i‖ = 1) :
    IsEigendecomposition A (UA * diagonal s) α where
  unitary := mul_mem h.unitary (diagonal_mem_unitaryGroup hs)
  strictAnti := h.strictAnti
  eq := by
    have hd : diagonal s * diagonal (fun i => (α i : 𝕜)) * (diagonal s)ᴴ =
        diagonal fun i => (α i : 𝕜) := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal]
      congr 1
      funext i
      have := RCLike.mul_conj (s i)
      rw [hs i] at this
      simp only [Pi.star_apply, RCLike.star_def]
      rw [mul_right_comm, this]
      simp
    conv_lhs => rw [h.eq, ← hd]
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- **Equation (9)** (`eq:9`): `‖Q A Q* - B‖² ≥ ∑ᵢ (αᵢ - βᵢ)²`, by Theorem 1, since the eigenvalues of
`Q A Q*` are those of `A`. -/
theorem le_norm_conj_sub_sq (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β)
    (hQ : Q ∈ unitaryGroup (Fin n) 𝕜) :
    ∑ i, (α i - β i) ^ 2 ≤ ‖Q * A * Qᴴ - B‖ ^ 2 :=
  theorem1 (hA.conj hQ).isHermitian hB.isHermitian hA.strictAnti.antitone hB.strictAnti.antitone
    (hA.conj hQ).charpoly_eq hB.charpoly_eq

/-- `Q = U_B S U_A*` is unitary. -/
theorem minimizer_mem (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β)
    (hs : ∀ i, ‖s i‖ = 1) : UB * diagonal s * UAᴴ ∈ unitaryGroup (Fin n) 𝕜 :=
  mul_mem (mul_mem hB.unitary (diagonal_mem_unitaryGroup hs)) (Unitary.star_mem hA.unitary)

/-- **Equation (10)** (`eq:10`): `‖Q A Q* - B‖² = ∑ᵢ (αᵢ - βᵢ)²` for `Q = U_B S U_A*`, because
`S Λ S* = Λ` and the norm is invariant under multiplication by unitary matrices. -/
theorem norm_minimizer_conj_sub_sq (hA : IsEigendecomposition A UA α)
    (hB : IsEigendecomposition B UB β) (hs : ∀ i, ‖s i‖ = 1) :
    ‖UB * diagonal s * UAᴴ * A * (UB * diagonal s * UAᴴ)ᴴ - B‖ ^ 2 = ∑ i, (α i - β i) ^ 2 := by
  have h1 : UB * diagonal s * UAᴴ * A * (UB * diagonal s * UAᴴ)ᴴ =
      UB * diagonal (fun i => (α i : 𝕜)) * UBᴴ := by
    have h2 := (hA.conj (hA.minimizer_mem hB hs)).eq
    have h3 : UB * diagonal s * UAᴴ * UA = UB * diagonal s := by
      rw [Matrix.mul_assoc, hA.conjTranspose_mul, Matrix.mul_one]
    rw [h2, h3]
    exact (IsEigendecomposition.mul_diagonal (A := UB * diagonal (fun i => (α i : 𝕜)) * UBᴴ)
      ⟨hB.unitary, hA.strictAnti, rfl⟩ hs).eq.symm
  have h4 : UB * diagonal (fun i => (α i : 𝕜)) * UBᴴ - B =
      UB * (diagonal (fun i => (α i : 𝕜)) - diagonal fun i => (β i : 𝕜)) * UBᴴ := by
    conv_lhs => rw [hB.eq]
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [h1, h4, ← star_eq_conjTranspose UB,
    frobenius_norm_mul_unitary (Unitary.star_mem hB.unitary), frobenius_norm_unitary_mul hB.unitary,
    diagonal_sub, frobenius_norm_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [diagonal_apply_ne' _ hj]) (by simp),
    diagonal_apply_eq, ← RCLike.ofReal_sub, RCLike.norm_ofReal, sq_abs]

/-- A unitary matrix that attains the minimum is one of the matrices `U_B S U_A*`. The matrix
`W = U_B* Q U_A` attains the least value of a linear function of the doubly stochastic matrix of the
numbers `|Wᵢⱼ|²`, which only the identity does when the eigenvalues are distinct, and so `W` is
diagonal. The paper states Equation (11) without this argument. -/
theorem exists_eq_of_norm_conj_sub_sq_le (hA : IsEigendecomposition A UA α)
    (hB : IsEigendecomposition B UB β) (hQ : Q ∈ unitaryGroup (Fin n) 𝕜)
    (h : ‖Q * A * Qᴴ - B‖ ^ 2 ≤ ∑ i, (α i - β i) ^ 2) :
    ∃ s : Fin n → 𝕜, (∀ i, ‖s i‖ = 1) ∧ Q = UB * diagonal s * UAᴴ := by
  set W := UBᴴ * (Q * UA) with hW
  have hWu : W ∈ unitaryGroup (Fin n) 𝕜 :=
    mul_mem (Unitary.star_mem hB.unitary) (mul_mem hQ hA.unitary)
  rw [frobenius_norm_sub_sq_eq (hA.conj hQ).unitary hB.unitary (hA.conj hQ).eq hB.eq] at h
  have hone := eq_one_of_sum_mul_le_of_mem_doublyStochastic (c := fun i j => (α j - β i) ^ 2)
    (normSq_mem_doublyStochastic hWu)
    (fun σ hσ => sum_sub_sq_lt_comp_perm hA.strictAnti hB.strictAnti hσ) le_rfl h
  have hentry : ∀ i j, ‖W i j‖ ^ 2 = if i = j then 1 else 0 := fun i j => by
    simpa [Matrix.one_apply] using congrFun (congrFun hone i) j
  have hdiag : W = diagonal fun i => W i i := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [diagonal_apply_ne _ hij]
      have := hentry i j
      rw [ite_eq_right hij] at this
      simpa using this
  refine ⟨fun i => W i i, fun i => ?_, ?_⟩
  · have := hentry i i
    rw [ite_eq_left rfl] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  · rw [← hdiag, hW, ← Matrix.mul_assoc UB, hB.mul_conjTranspose, Matrix.one_mul, Matrix.mul_assoc,
      hA.mul_conjTranspose, Matrix.mul_one]

end IsEigendecomposition

end Umeyama1988
