module

public import Umeyama1988.Section4.Criterion
public import Umeyama1988.Spectral.Near
public import Umeyama1988.Spectral.Distinct

/-! # Section IV: directed graphs

Theorem 3 and the method for directed graphs, with the Hermitian matrices `E_G` and `E_H` in place of the
adjacency matrices. The arguments are those of `Umeyama1988/Spectral/`, over `ℂ`. -/

@[expose] public section

namespace Umeyama1988

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {G H : WeightedGraph n} {C D WC WD WG WH : Matrix (Fin n) (Fin n) ℂ}
  {γ δ : Fin n → ℝ}

/-- **Theorem 3** (`thm:3`): for Hermitian matrices `C = W_C Γ_C W_C*` and `D = W_D Γ_D W_D*` with distinct
eigenvalues, the minimum of `‖T C T* - D‖²` over the unitary matrices `T` is `∑ᵢ (γᵢ - δᵢ)²`, and it is
attained for `T = W_D S W_C*`, for every diagonal matrix `S` of complex numbers of absolute value
`1`. -/
theorem theorem3 (hC : IsEigendecomposition C WC γ) (hD : IsEigendecomposition D WD δ) :
    (∀ s : Fin n → ℂ, (∀ i, ‖s i‖ = 1) →
      WD * diagonal s * WCᴴ ∈ unitaryGroup (Fin n) ℂ ∧
      ‖WD * diagonal s * WCᴴ * C * (WD * diagonal s * WCᴴ)ᴴ - D‖ ^ 2 = ∑ i, (γ i - δ i) ^ 2) ∧
    ∀ T ∈ unitaryGroup (Fin n) ℂ, ∑ i, (γ i - δ i) ^ 2 ≤ ‖T * C * Tᴴ - D‖ ^ 2 :=
  ⟨fun _ hs => ⟨hC.minimizer_mem hD hs, hC.norm_minimizer_conj_sub_sq hD hs⟩,
    fun _ hT => hC.le_norm_conj_sub_sq hD hT⟩

/-- The unitary matrices that attain the minimum of Theorem 3 (`thm:3-minimizers`) are the matrices
`W_D S W_C*`. -/
theorem theorem3_minimizers (hC : IsEigendecomposition C WC γ) (hD : IsEigendecomposition D WD δ)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T ∈ unitaryGroup (Fin n) ℂ) :
    (∀ R ∈ unitaryGroup (Fin n) ℂ, ‖T * C * Tᴴ - D‖ ^ 2 ≤ ‖R * C * Rᴴ - D‖ ^ 2) ↔
      ∃ s : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ T = WD * diagonal s * WCᴴ := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (theorem3 hC hD).1 1 fun _ => norm_one
    have h3 := h _ h1
    rw [h2] at h3
    exact hC.exists_eq_of_norm_conj_sub_sq_le hD hT h3
  · rintro ⟨s, hs, rfl⟩ R hR
    rw [((theorem3 hC hD).1 s hs).2]
    exact (theorem3 hC hD).2 R hR

/-- **Equations (15) to (24) for directed graphs** (`sec4:isomorphic`). -/
theorem directed_isomorphic (hG : IsEigendecomposition G.hermitian WG γ)
    (hH : IsEigendecomposition H.hermitian WH δ) {Φ : Equiv.Perm (Fin n)}
    (hΦ : criterion G H Φ = 0) :
    (∃ s : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ permutationMatrix ℂ Φ = WH * diagonal s * WGᴴ) ∧
    matchingTrace WG WH Φ = n ∧ IsMethodOutput WG WH Φ := by
  rw [criterion_eq_matrixCriterion_hermitian] at hΦ
  refine ⟨?_, equation24 hG hH hΦ, isMethodOutput_of_eq_zero hG hH hΦ⟩
  rw [matrixCriterion_eq_zero_iff_conj, ← conjTranspose_permutationMatrix] at hΦ
  exact hG.equation16 hH (permutationMatrix_mem_unitaryGroup Φ) hΦ

/-- **When the method is correct** (`sec4:method`), for directed graphs. -/
theorem directed_method_correct (hG : IsEigendecomposition G.hermitian WG γ)
    (hH : IsEigendecomposition H.hermitian WH δ) (hiso : Isomorphic G H) :
    (∀ Φ, IsMethodOutput WG WH Φ → IsOptimum G H Φ) ↔
      ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix WG (σ i) k = absMatrix WG i k) →
        ∀ i j, G.weight (σ i) (σ j) = G.weight i j := by
  obtain ⟨Φ₀, hΦ₀⟩ := id hiso
  rw [criterion_eq_matrixCriterion_hermitian] at hΦ₀
  simp only [isOptimum_iff hiso, criterion_eq_matrixCriterion_hermitian]
  rw [forall_isMethodOutput_iff hG hH hΦ₀]
  simp only [← criterion_eq_matrixCriterion_hermitian, criterion_eq_zero_iff]
  rfl

/-- **Nearly isomorphic graphs** (`sec4:nearly`), for directed graphs. -/
theorem directed_nearly_isomorphic (hG : IsEigendecomposition G.hermitian WG γ)
    (hrows : ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix WG (σ i) k = absMatrix WG i k) →
      ∀ i j, G.weight (σ i) (σ j) = G.weight i j) :
    ∃ ε > 0, ∀ (H : WeightedGraph n) (WH : Matrix (Fin n) (Fin n) ℂ) (δ : Fin n → ℝ),
      IsEigendecomposition H.hermitian WH δ → ∀ Φ, criterion G H Φ < ε →
        IsOptimum G H Φ ∧ ∀ Ψ, IsMethodOutput WG WH Ψ ↔ IsOptimum G H Ψ := by
  obtain ⟨ε, hε, h⟩ := exists_forall_isMethodOutput_iff hG fun σ hσ => by
    rw [← criterion_eq_matrixCriterion_hermitian]
    exact criterion_eq_zero_iff.2 (hrows σ hσ)
  refine ⟨ε, hε, fun H WH δ hH Φ hΦ => ?_⟩
  simp only [IsOptimum, criterion_eq_matrixCriterion_hermitian] at hΦ ⊢
  exact h _ WH δ hH Φ hΦ

end Umeyama1988
