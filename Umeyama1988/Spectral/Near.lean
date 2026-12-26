module

public import Umeyama1988.Spectral.Isomorphic
public import Umeyama1988.Spectral.Perturbation

/-! # Nearly isomorphic graphs

Over `ℝ` or `ℂ`. If the matching `Φ` has a small criterion, the rows of `Ū_H` are close to the
corresponding rows of `Ū_G` (`norm_sub_norm_le`), and so the matchings that maximize the trace are found
among those that preserve the rows of `Ū_G`. A small change of the two matrices does not make a matching
optimum that was not (`exists_forall_optimum_of_norm_sub_lt`). -/

@[expose] public section

namespace Umeyama1988

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {A B UA UB : Matrix (Fin n) (Fin n) 𝕜} {α β : Fin n → ℝ}
  {Φ Ψ σ : Equiv.Perm (Fin n)}

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_le {ι : Type*} [Finite ι] {p : ι → Prop} {f : ι → ℝ}
    (hf : ∀ i, p i → 0 < f i) : ∃ g > 0, ∀ i, p i → g ≤ f i := by
  rcases isEmpty_or_nonempty {i // p i} with h | h
  · exact ⟨1, one_pos, fun i hi => (h.false ⟨i, hi⟩).elim⟩
  · obtain ⟨i, hi⟩ := Finite.exists_min fun i : {i // p i} => f i
    exact ⟨f i, hf i i.2, fun j hj => hi ⟨j, hj⟩⟩

theorem norm_submatrix_equiv (M : Matrix (Fin n) (Fin n) 𝕜) (σ : Equiv.Perm (Fin n)) :
    ‖M.submatrix σ σ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [frobenius_norm_sq, frobenius_norm_sq, ← Equiv.sum_comp σ fun i => ∑ j, ‖M i j‖ ^ 2]
  exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ fun j => ‖M (σ i) j‖ ^ 2

theorem sqrt_matrixCriterion (A B : Matrix (Fin n) (Fin n) 𝕜) (Φ : Equiv.Perm (Fin n)) :
    √(matrixCriterion A B Φ) = ‖A - B.submatrix Φ Φ‖ := by
  rw [show matrixCriterion A B Φ = ‖A - B.submatrix Φ Φ‖ ^ 2 by rw [frobenius_norm_sq]; rfl,
    Real.sqrt_sq (norm_nonneg _)]

/-- `√J` satisfies a triangle inequality for the composition of matchings. -/
theorem sqrt_matrixCriterion_le (A B : Matrix (Fin n) (Fin n) 𝕜) (Φ σ : Equiv.Perm (Fin n)) :
    √(matrixCriterion A A σ) ≤ √(matrixCriterion A B (Φ * σ)) + √(matrixCriterion A B Φ) := by
  simp only [sqrt_matrixCriterion]
  rw [← norm_submatrix_equiv (A - B.submatrix Φ Φ) σ]
  have h : A - A.submatrix σ σ = (A - B.submatrix (Φ * σ) (Φ * σ)) -
      (A - B.submatrix Φ Φ).submatrix σ σ := by
    ext i j
    simp
  rw [h]
  exact norm_sub_le _ _

/-- `√J` changes at most by the sum of the changes of the two matrices. -/
theorem sqrt_matrixCriterion_le_add (A B A' B' : Matrix (Fin n) (Fin n) 𝕜)
    (Φ : Equiv.Perm (Fin n)) :
    √(matrixCriterion A B Φ) ≤ √(matrixCriterion A' B' Φ) + (‖A - A'‖ + ‖B - B'‖) := by
  simp only [sqrt_matrixCriterion]
  rw [← norm_submatrix_equiv (B - B') Φ]
  have h : A - B.submatrix Φ Φ = (A' - B'.submatrix Φ Φ) + ((A - A') - (B - B').submatrix Φ Φ) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.submatrix_apply]
    ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)

/-- **Small perturbations** (`sec3:small-perturbations`), for the optimum: a matching that is optimum
for matrices sufficiently close to `A` and `B` is optimum for `A` and `B`. -/
theorem exists_forall_optimum_of_norm_sub_lt (A B : Matrix (Fin n) (Fin n) 𝕜) :
    ∃ ε > 0, ∀ A' B' : Matrix (Fin n) (Fin n) 𝕜, ‖A - A'‖ < ε → ‖B - B'‖ < ε →
      ∀ Φ, (∀ Ψ, matrixCriterion A' B' Φ ≤ matrixCriterion A' B' Ψ) →
        ∀ Ψ, matrixCriterion A B Φ ≤ matrixCriterion A B Ψ := by
  obtain ⟨g, hg, hgap⟩ := exists_pos_forall_le
    (ι := Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (p := fun q => √(matrixCriterion A B q.2) < √(matrixCriterion A B q.1))
    (f := fun q => √(matrixCriterion A B q.1) - √(matrixCriterion A B q.2))
    fun q hq => sub_pos.2 hq
  refine ⟨g / 4, by positivity, fun A' B' hA hB Φ hΦ Ψ => ?_⟩
  by_contra! h
  have h1 := hgap (Φ, Ψ) (Real.sqrt_lt_sqrt (matrixCriterion_nonneg _ _ _) h)
  have h2 := sqrt_matrixCriterion_le_add A B A' B' Φ
  have h3 := sqrt_matrixCriterion_le_add A' B' A B Ψ
  have h4 := Real.sqrt_le_sqrt (hΦ Ψ)
  rw [norm_sub_rev A' A, norm_sub_rev B' B] at h3
  simp only at h1
  linarith

/-- For a matching with a small criterion, corresponding entries of `Ū_G` and `Ū_H` are close. -/
theorem norm_sub_norm_le (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β)
    {g : ℝ} (hg : ∀ i j, i ≠ j → g ≤ |α i - α j|) (hd : 4 * √(matrixCriterion A B Φ) < g)
    (j k : Fin n) : |‖UB (Φ j) k‖ - ‖UA j k‖| ≤ 3 * √(matrixCriterion A B Φ) / g := by
  set P := permutationMatrix 𝕜 Φ
  have hP : P ∈ unitaryGroup (Fin n) 𝕜 := permutationMatrix_mem_unitaryGroup Φ
  have hX := hA.conj hP
  have hres : B * (P * UA) - P * UA * diagonal (fun i => (α i : 𝕜)) =
      -((P * A * Pᴴ - B) * (P * UA)) := by
    have h1 : P * A * Pᴴ * (P * UA) = P * UA * diagonal fun i => (α i : 𝕜) := by
      conv_lhs => rw [hX.eq]
      rw [Matrix.mul_assoc, hX.conjTranspose_mul, Matrix.mul_one]
    rw [Matrix.sub_mul, h1, neg_sub]
  have hnorm : ‖B * (P * UA) - P * UA * diagonal (fun i => (α i : 𝕜))‖ ^ 2 =
      √(matrixCriterion A B Φ) ^ 2 := by
    rw [hres, norm_neg, frobenius_norm_mul_unitary hX.unitary, conjTranspose_permutationMatrix,
      norm_conj_permutationMatrix_sub_sq, Real.sq_sqrt (matrixCriterion_nonneg _ _ _)]
  obtain ⟨-, s, hs, h⟩ := hB.approx (X := P * UA) (κ := 0) hA.strictAnti hg (Real.sqrt_nonneg _) hd
    (by norm_num) (fun k => by
      rw [← hnorm, frobenius_norm_sq, Finset.sum_comm]
      exact Finset.single_le_sum (f := fun k => ∑ i, ‖(B * (P * UA) - P * UA *
        diagonal fun i => (α i : 𝕜)) i k‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ k))
    (fun k => by rw [sum_norm_sq_col_of_mem_unitaryGroup hX.unitary]; simp)
  have h1 := h (Φ j) k
  rw [permutationMatrix_mul_apply, Equiv.symm_apply_apply, add_zero] at h1
  refine le_trans ?_ h1
  have h2 := abs_norm_sub_norm_le (UB (Φ j) k * s k) (UA j k)
  rwa [norm_mul, hs, mul_one] at h2

/-- **Nearly isomorphic graphs** (`sec3:nearly`), over `ℝ` or `ℂ`: if every permutation that preserves
the rows of `Ū_G` is an automorphism, and the criterion of `Φ` is below a bound that depends on `G`
only, then `Φ` is optimum, and the matchings that maximize the trace are the optimum ones. -/
theorem exists_forall_isMethodOutput_iff (hA : IsEigendecomposition A UA α)
    (hrows : ∀ σ : Equiv.Perm (Fin n), (∀ i k, ‖UA (σ i) k‖ = ‖UA i k‖) →
      matrixCriterion A A σ = 0) :
    ∃ ε > 0, ∀ (B UB : Matrix (Fin n) (Fin n) 𝕜) (β : Fin n → ℝ), IsEigendecomposition B UB β →
      ∀ Φ, matrixCriterion A B Φ < ε → (∀ Ψ, matrixCriterion A B Φ ≤ matrixCriterion A B Ψ) ∧
        ∀ Ψ, IsMethodOutput UA UB Ψ ↔ ∀ Ψ', matrixCriterion A B Ψ ≤ matrixCriterion A B Ψ' := by
  -- the least distance between two eigenvalues
  obtain ⟨g, hg, hgap⟩ := exists_pos_forall_le (ι := Fin n × Fin n) (p := fun q => q.1 ≠ q.2)
    (f := fun q => |α q.1 - α q.2|)
    fun q hq => abs_pos.2 (sub_ne_zero.2 fun h => hq (hA.strictAnti.injective h))
  -- the least criterion of a permutation that is not an automorphism
  obtain ⟨m, hm, hmin⟩ := exists_pos_forall_le (ι := Equiv.Perm (Fin n))
    (p := fun σ => matrixCriterion A A σ ≠ 0) (f := fun σ => √(matrixCriterion A A σ))
    fun σ hσ => Real.sqrt_pos.2 ((matrixCriterion_nonneg _ _ _).lt_of_ne' hσ)
  -- the least loss of trace of a permutation that does not preserve the rows
  obtain ⟨δ, hδ, hloss⟩ := exists_pos_forall_le (ι := Equiv.Perm (Fin n))
    (p := fun σ => ¬ ∀ j k, ‖UA (σ j) k‖ = ‖UA j k‖) (f := fun σ => n - matchingTrace UA UA σ)
    fun σ hσ => sub_pos.2 ((equation22 hA.unitary hA.unitary σ).lt_of_ne fun h =>
      hσ ((matchingTrace_eq_iff hA.unitary hA.unitary).1 h))
  set D := min (g / 8) (min (m / 4) (δ * g / (12 * n ^ 2 + 12))) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D ^ 2, by positivity, fun B UB β hB Φ hΦ => ?_⟩
  set d := √(matrixCriterion A B Φ) with hd
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hdD : d < D := (Real.sqrt_lt' hD0).2 hΦ
  have hdg : 4 * d < g := by
    have : D ≤ g / 8 := min_le_left _ _
    linarith
  have hdm : 2 * d < m := by
    have : D ≤ m / 4 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hdδ : 2 * (n ^ 2 * (3 * d / g)) < δ := by
    have h1 : D ≤ δ * g / (12 * n ^ 2 + 12) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 := (lt_div_iff₀ (by positivity)).1 (hdD.trans_le h1)
    have h3 : 2 * (n ^ 2 * (3 * d / g)) = 6 * n ^ 2 * d / g := by ring
    rw [h3, div_lt_iff₀ hg]
    nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) hd0]
  have hclose := norm_sub_norm_le hA hB (fun i j hij => hgap (i, j) hij) hdg
  -- the matchings are `Φ ∘ σ`; those of the automorphisms `σ` are optimum
  have hopt : ∀ σ : Equiv.Perm (Fin n), matrixCriterion A A σ ≠ 0 →
      matrixCriterion A B Φ < matrixCriterion A B (Φ * σ) := fun σ hσ => by
    have h1 := sqrt_matrixCriterion_le A B Φ σ
    have h2 := hmin σ hσ
    refine (Real.sqrt_lt_sqrt_iff (matrixCriterion_nonneg _ _ _)).1 ?_
    linarith
  have hle : ∀ Ψ, matrixCriterion A B Φ ≤ matrixCriterion A B Ψ := fun Ψ => by
    have h1 : Ψ = Φ * (Φ⁻¹ * Ψ) := by simp
    by_cases h : matrixCriterion A A (Φ⁻¹ * Ψ) = 0
    · rw [h1, matrixCriterion_mul_of_eq_zero h]
    · rw [h1]
      exact (hopt _ h).le
  have hoptiff : ∀ σ : Equiv.Perm (Fin n), (∀ Ψ', matrixCriterion A B (Φ * σ) ≤
      matrixCriterion A B Ψ') ↔ matrixCriterion A A σ = 0 := fun σ => by
    refine ⟨fun h => ?_, fun h Ψ' => ?_⟩
    · by_contra h1
      exact absurd (h Φ) (not_le.2 (hopt σ h1))
    · rw [matrixCriterion_mul_of_eq_zero h]
      exact hle Ψ'
  -- the traces
  have htrace : ∀ σ : Equiv.Perm (Fin n),
      |matchingTrace UA UB (Φ * σ) - matchingTrace UA UA σ| ≤ n ^ 2 * (3 * d / g) := fun σ => by
    rw [matchingTrace_eq, matchingTrace_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ j, |∑ k, ‖UB ((Φ * σ) j) k‖ * ‖UA j k‖ - ∑ k, ‖UA (σ j) k‖ * ‖UA j k‖| ≤
        n * (3 * d / g) := fun j => by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
        (b := ∑ _k : Fin n, 3 * d / g) (by simp))
      rw [← sub_mul, abs_mul, abs_norm]
      have h2 := sum_norm_sq_row_of_mem_unitaryGroup hA.unitary j
      have h3 := Finset.single_le_sum (f := fun i => ‖UA j i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ k)
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((sq_le_one_iff₀ (norm_nonneg _)).1 (h3.trans h2.le))).trans (hclose (σ j) k)
    refine (Finset.sum_le_sum fun j _ => h1 j).trans (le_of_eq ?_)
    simp
    ring
  have hself : matchingTrace UA UA (1 : Equiv.Perm (Fin n)) = n :=
    (matchingTrace_eq_iff hA.unitary hA.unitary).2 fun j k => rfl
  have hout : ∀ σ : Equiv.Perm (Fin n), (¬ ∀ i k, ‖UA (σ i) k‖ = ‖UA i k‖) →
      matchingTrace UA UB (Φ * σ) < matchingTrace UA UB Φ := fun σ hσ => by
    have h1 := (abs_le.1 (htrace σ)).2
    have h2 := (abs_le.1 (htrace 1)).1
    have h3 := hloss σ hσ
    rw [mul_one, hself] at h2
    linarith
  have hsame : ∀ σ : Equiv.Perm (Fin n), (∀ i k, ‖UA (σ i) k‖ = ‖UA i k‖) →
      matchingTrace UA UB (Φ * σ) = matchingTrace UA UB Φ := fun σ hσ => by
    rw [matchingTrace_eq, matchingTrace_eq,
      ← Equiv.sum_comp σ fun j => ∑ k, ‖UB (Φ j) k‖ * ‖UA j k‖]
    simp [hσ]
  refine ⟨hle, fun Ψ => ?_⟩
  obtain ⟨σ, rfl⟩ : ∃ σ, Ψ = Φ * σ := ⟨Φ⁻¹ * Ψ, by simp⟩
  rw [hoptiff]
  constructor
  · intro h
    refine hrows σ ?_
    by_contra h1
    exact absurd (h Φ) (not_le.2 (hout σ h1))
  · intro h Ψ'
    rw [hsame σ (norm_apply_eq_of_eq_zero hA hA h)]
    obtain ⟨τ, rfl⟩ : ∃ τ, Ψ' = Φ * τ := ⟨Φ⁻¹ * Ψ', by simp⟩
    by_cases h1 : ∀ i k, ‖UA (τ i) k‖ = ‖UA i k‖
    · exact (hsame τ h1).le
    · exact (hout τ h1).le

end Umeyama1988
