module

public import Umeyama1988.Section2
public import Umeyama1988.Spectral.Near
public import Umeyama1988.Spectral.Distinct

/-! # Section III: undirected graphs

Theorem 2 and the method for undirected graphs: the orthogonal matrices that minimize the criterion,
the case of isomorphic graphs, when the method is correct, nearly isomorphic graphs, and the two
remarks on perturbations. The arguments are those of `Umeyama1988/Spectral/`, over `ℝ`. -/

@[expose] public section

namespace Umeyama1988

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {G H : WeightedGraph n} {A B UA UB UG UH : Matrix (Fin n) (Fin n) ℝ}
  {α β : Fin n → ℝ}

theorem norm_eq_one_iff_sign {x : ℝ} : ‖x‖ = 1 ↔ x = 1 ∨ x = -1 := by
  rw [Real.norm_eq_abs, abs_eq zero_le_one]

theorem forall_norm_eq_one_iff {s : Fin n → ℝ} :
    (∀ i, ‖s i‖ = 1) ↔ ∀ i, s i = 1 ∨ s i = -1 :=
  forall_congr' fun _ => norm_eq_one_iff_sign

/-- **Theorem 2** (`thm:2`): for real symmetric matrices `A = U_A Λ_A U_Aᵀ` and `B = U_B Λ_B U_Bᵀ` with
distinct eigenvalues, the minimum of `‖Q A Qᵀ - B‖²` over the orthogonal matrices `Q` is
`∑ᵢ (αᵢ - βᵢ)²`, and it is attained for `Q = U_B S U_Aᵀ`, for every diagonal matrix `S` of signs. -/
theorem theorem2 (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β) :
    (∀ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      UB * diagonal s * UAᵀ ∈ orthogonalGroup (Fin n) ℝ ∧
      ‖UB * diagonal s * UAᵀ * A * (UB * diagonal s * UAᵀ)ᵀ - B‖ ^ 2 = ∑ i, (α i - β i) ^ 2) ∧
    ∀ Q ∈ orthogonalGroup (Fin n) ℝ, ∑ i, (α i - β i) ^ 2 ≤ ‖Q * A * Qᵀ - B‖ ^ 2 := by
  refine ⟨fun s hs => ?_, fun Q hQ => ?_⟩
  · have h1 := forall_norm_eq_one_iff.2 hs
    have h2 := hA.minimizer_mem hB h1
    have h3 := hA.norm_minimizer_conj_sub_sq hB h1
    simp only [conjTranspose_eq_transpose_of_trivial] at h2 h3
    exact ⟨h2, h3⟩
  · have h := hA.le_norm_conj_sub_sq hB hQ
    rwa [conjTranspose_eq_transpose_of_trivial] at h

/-- **Equation (11)** (`eq:11`): the orthogonal matrices that minimize `‖Q A Qᵀ - B‖²` are the matrices
`U_B S U_Aᵀ`, where `S` is a diagonal matrix of signs. The paper gets from Theorem 2 that these matrices
minimize it; that there are no others is `IsEigendecomposition.exists_eq_of_norm_conj_sub_sq_le`.

Departure from the paper: the paper does not show that there are no others. The proof is by the case of
equality for doubly stochastic matrices. -/
theorem equation11 (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) :
    (∀ R ∈ orthogonalGroup (Fin n) ℝ, ‖Q * A * Qᵀ - B‖ ^ 2 ≤ ‖R * A * Rᵀ - B‖ ^ 2) ↔
      ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ Q = UB * diagonal s * UAᵀ := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (theorem2 hA hB).1 1 fun _ => Or.inl rfl
    have h3 := h _ h1
    rw [h2] at h3
    obtain ⟨s, hs, hQs⟩ := hA.exists_eq_of_norm_conj_sub_sq_le hB hQ
      (by rwa [conjTranspose_eq_transpose_of_trivial])
    exact ⟨s, forall_norm_eq_one_iff.1 hs, by rwa [conjTranspose_eq_transpose_of_trivial] at hQs⟩
  · rintro ⟨s, hs, rfl⟩ R hR
    rw [((theorem2 hA hB).1 s hs).2]
    exact (theorem2 hA hB).2 R hR

/-- **Equations (15) to (24)** (`sec3:isomorphic`): let `Φ` be an isomorphism between the undirected
graphs `G` and `H`. Its matrix is `P = U_H S U_Gᵀ` for a diagonal matrix `S` of signs,
`tr(Pᵀ Ū_H Ū_Gᵀ) = n`, and `P` maximizes this trace over the permutation matrices. -/
theorem isomorphic (hG : IsEigendecomposition G.adjacency UG α)
    (hH : IsEigendecomposition H.adjacency UH β) {Φ : Equiv.Perm (Fin n)}
    (hΦ : criterion G H Φ = 0) :
    (∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      permutationMatrix ℝ Φ = UH * diagonal s * UGᵀ) ∧
    matchingTrace UG UH Φ = n ∧ IsMethodOutput UG UH Φ := by
  have hP := ((equation4 G H).1 Φ).1 hΦ
  rw [criterion_eq_matrixCriterion] at hΦ
  refine ⟨?_, equation24 hG hH hΦ, isMethodOutput_of_eq_zero hG hH hΦ⟩
  rw [← conjTranspose_permutationMatrix] at hP
  obtain ⟨s, hs, h⟩ := hG.equation16 hH (permutationMatrix_mem_unitaryGroup Φ) hP
  exact ⟨s, forall_norm_eq_one_iff.1 hs, by rwa [conjTranspose_eq_transpose_of_trivial] at h⟩

/-- **When the method is correct** (`sec3:method`): for isomorphic graphs, every permutation matrix
that maximizes the trace is an optimum matching if and only if every permutation of the nodes of `G`
that preserves the rows of `Ū_G` is an automorphism of `G`. The paper states the conclusion without the
condition, which `path_counterexample` refutes.

Departure from the paper: the paper concludes that a matrix that maximizes the trace is optimum from the
fact that the matrix of an isomorphism maximizes it, which does not follow. The proof is by the case of
equality in Equation (22): the trace is `n` if and only if corresponding rows are equal. -/
theorem method_correct (hG : IsEigendecomposition G.adjacency UG α)
    (hH : IsEigendecomposition H.adjacency UH β) (hiso : Isomorphic G H) :
    (∀ Φ, IsMethodOutput UG UH Φ → IsOptimum G H Φ) ↔
      ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix UG (σ i) k = absMatrix UG i k) →
        ∀ i j, G.weight (σ i) (σ j) = G.weight i j := by
  obtain ⟨Φ₀, hΦ₀⟩ := id hiso
  rw [criterion_eq_matrixCriterion] at hΦ₀
  simp only [isOptimum_iff hiso, criterion_eq_matrixCriterion]
  rw [forall_isMethodOutput_iff hG hH hΦ₀]
  simp only [matrixCriterion_eq_zero_iff]
  rfl

/-- **Nearly isomorphic graphs** (`sec3:nearly`), under the condition of `method_correct`: when a
matching `Φ` has a criterion below a bound that depends on `G` only, `Φ` is optimum, and the matchings
that the method can return are the optimum ones.

Departure from the paper: the paper gives no argument ("it can be expected"). The proof is by the
continuity of the eigenvalues and the eigenvectors, from the residual and the gap between the
eigenvalues. -/
theorem nearly_isomorphic (hG : IsEigendecomposition G.adjacency UG α)
    (hrows : ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix UG (σ i) k = absMatrix UG i k) →
      ∀ i j, G.weight (σ i) (σ j) = G.weight i j) :
    ∃ ε > 0, ∀ (H : WeightedGraph n) (UH : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → ℝ),
      IsEigendecomposition H.adjacency UH β → ∀ Φ, criterion G H Φ < ε →
        IsOptimum G H Φ ∧ ∀ Ψ, IsMethodOutput UG UH Ψ ↔ IsOptimum G H Ψ := by
  obtain ⟨ε, hε, h⟩ := exists_forall_isMethodOutput_iff hG fun σ hσ =>
    matrixCriterion_eq_zero_iff.2 (hrows σ hσ)
  refine ⟨ε, hε, fun H UH β hH Φ hΦ => ?_⟩
  simp only [IsOptimum, criterion_eq_matrixCriterion] at hΦ ⊢
  exact h _ UH β hH Φ hΦ

/-- **Multiple eigenvalues** (`sec3:multiple-roots`): arbitrarily close to an undirected graph there is
an undirected graph whose adjacency matrix has distinct eigenvalues. Only weights of arcs change. -/
theorem multiple_eigenvalues (hG : G.IsUndirected) {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : WeightedGraph n, G'.IsUndirected ∧ (∀ i, G'.weight i i = G.weight i i) ∧
      (∀ i j, |G'.weight i j - G.weight i j| < ε) ∧
      ∃ U α, IsEigendecomposition G'.adjacency U α := by
  have hherm : G.adjacency.IsHermitian := by
    ext i j
    exact hG j i
  obtain ⟨ε', hε', h⟩ := exists_isEigendecomposition_add_pathMatrix hherm
  set t := min ε ε' / 2 with ht
  have ht0 : 0 < t := by positivity
  have hm := lt_min hε hε'
  have htε : t < ε := by linarith [min_le_left ε ε']
  have htε' : t < ε' := by linarith [min_le_right ε ε']
  have hp : ∀ i j, 0 ≤ pathMatrix ℝ n i j ∧ pathMatrix ℝ n i j ≤ 1 := fun i j => by
    simp only [pathMatrix, Matrix.of_apply]
    split_ifs <;> norm_num
  refine ⟨⟨fun i j => G.weight i j + t * pathMatrix ℝ n i j, fun i j =>
    add_nonneg (G.nonneg i j) (mul_nonneg ht0.le (hp i j).1)⟩, fun i j => ?_, fun i => ?_,
    fun i j => ?_, ?_⟩
  · have h1 : pathMatrix ℝ n i j = pathMatrix ℝ n j i := by simp [pathMatrix, or_comm]
    simp only [hG i j, h1]
  · simp [pathMatrix]
  · simp only [add_sub_cancel_left]
    rw [abs_of_nonneg (mul_nonneg ht0.le (hp i j).1)]
    nlinarith [hp i j]
  · exact h t ht0 htε'

/-- **Small perturbations** (`sec3:small-perturbations`): a matching that is optimum after a
sufficiently small change of the weights of `G` and `H` is optimum for `G` and `H`. The same is false of
the matchings that the method returns: `perturbation_counterexample`. -/
theorem small_perturbations (G H : WeightedGraph n) :
    ∃ ε > 0, ∀ G' H' : WeightedGraph n, (∀ i j, |G'.weight i j - G.weight i j| < ε) →
      (∀ i j, |H'.weight i j - H.weight i j| < ε) → ∀ Φ, IsOptimum G' H' Φ → IsOptimum G H Φ := by
  obtain ⟨ε, hε, h⟩ := exists_forall_optimum_of_norm_sub_lt G.adjacency H.adjacency
  have key : ∀ K K' : WeightedGraph n, (∀ i j, |K'.weight i j - K.weight i j| < ε / (n + 1)) →
      ‖K.adjacency - K'.adjacency‖ < ε := fun K K' hK => by
    have h1 : ‖K.adjacency - K'.adjacency‖ ^ 2 ≤ (n * (ε / (n + 1))) ^ 2 := by
      rw [frobenius_norm_sq]
      calc _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (ε / (n + 1)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
            rw [Matrix.sub_apply, norm_sub_rev]
            exact (hK i j).le
        _ = _ := by simp; ring
    refine (le_of_sq_le_sq h1 (by positivity)).trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨ε / (n + 1), by positivity, fun G' H' hG hH Φ hΦ => ?_⟩
  simp only [IsOptimum, criterion_eq_matrixCriterion] at hΦ ⊢
  exact h _ _ (key G G' hG) (key H H' hH) Φ hΦ

end Umeyama1988
