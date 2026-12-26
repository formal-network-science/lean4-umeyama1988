module

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum

/-! # Unitary matrices, the Frobenius norm and diagonalizations

The Frobenius norm is invariant under multiplication by unitary matrices, and the squares of the
absolute values of the entries of a unitary matrix form a doubly stochastic matrix. For two
diagonalized matrices `A = U diag(α) U*` and `B = V diag(β) V*`, with `W = V* U`,
`‖A - B‖² = ∑ᵢⱼ |Wᵢⱼ|² (αⱼ - βᵢ)²`. -/

@[expose] public section

/-- Two families with the same values, counted with multiplicity, differ by a permutation of the
indices. -/
theorem exists_perm_of_map_univ_eq {ι γ : Type*} [Fintype ι] {f g : ι → γ}
    (h : Multiset.map f Finset.univ.val = Multiset.map g Finset.univ.val) :
    ∃ σ : Equiv.Perm ι, ∀ i, g (σ i) = f i := by
  classical
  have e : ∀ c, Nonempty ({i // f i = c} ≃ {i // g i = c}) := fun c => Fintype.card_eq.1 <| by
    have hc := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, eq_comm] using hc
  exact ⟨Equiv.ofFiberEquiv fun c => (e c).some, Equiv.ofFiberEquiv_map _⟩

namespace Matrix

open scoped Matrix.Norms.Frobenius

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B U V W : Matrix ι ι 𝕜} {α β : ι → ℝ}

omit [DecidableEq ι] in
theorem frobenius_norm_sq {κ : Type*} [Fintype κ] (A : Matrix ι κ 𝕜) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  have h : 0 ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by positivity
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt h

theorem ofReal_frobenius_norm_sq {κ : Type*} [Fintype κ] (A : Matrix κ κ 𝕜) : ((‖A‖ ^ 2 : ℝ) : 𝕜) = trace (Aᴴ * A) := by
  rw [frobenius_norm_sq, Finset.sum_comm]
  simp [trace, Matrix.mul_apply, RCLike.star_def, RCLike.conj_mul]

theorem frobenius_norm_unitary_mul (hU : U ∈ unitaryGroup ι 𝕜) (X : Matrix ι ι 𝕜) :
    ‖U * X‖ = ‖X‖ := by
  have h : ((‖U * X‖ ^ 2 : ℝ) : 𝕜) = ((‖X‖ ^ 2 : ℝ) : 𝕜) := by
    rw [ofReal_frobenius_norm_sq, ofReal_frobenius_norm_sq, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Uᴴ, ← star_eq_conjTranspose U, mem_unitaryGroup_iff'.1 hU, Matrix.one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (RCLike.ofReal_injective h)

theorem frobenius_norm_mul_unitary (hU : U ∈ unitaryGroup ι 𝕜) (X : Matrix ι ι 𝕜) :
    ‖X * U‖ = ‖X‖ := by
  have h := frobenius_norm_unitary_mul (Unitary.star_mem hU) Xᴴ
  rwa [star_eq_conjTranspose, ← conjTranspose_mul, frobenius_norm_conjTranspose,
    frobenius_norm_conjTranspose] at h

/-- The rows of a unitary matrix are unit vectors. -/
theorem sum_norm_sq_row_of_mem_unitaryGroup (hU : U ∈ unitaryGroup ι 𝕜) (i : ι) :
    ∑ j, ‖U i j‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hU) i) i
  simp only [Matrix.mul_apply, Matrix.star_apply, RCLike.star_def, RCLike.mul_conj, one_apply_eq] at h
  exact_mod_cast h

theorem sum_norm_sq_col_of_mem_unitaryGroup (hU : U ∈ unitaryGroup ι 𝕜) (j : ι) :
    ∑ i, ‖U i j‖ ^ 2 = 1 := by
  simpa [Matrix.star_apply] using sum_norm_sq_row_of_mem_unitaryGroup (Unitary.star_mem hU) j

theorem normSq_mem_doublyStochastic (hU : U ∈ unitaryGroup ι 𝕜) :
    (of fun i j => ‖U i j‖ ^ 2) ∈ doublyStochastic ℝ ι := by
  rw [mem_doublyStochastic_iff_sum]
  exact ⟨fun i j => sq_nonneg _, sum_norm_sq_row_of_mem_unitaryGroup hU,
    sum_norm_sq_col_of_mem_unitaryGroup hU⟩

/-- `‖A - B‖² = ∑ᵢⱼ |Wᵢⱼ|² (αⱼ - βᵢ)²` for `A = U diag(α) U*`, `B = V diag(β) V*` and `W = V* U`. -/
theorem frobenius_norm_sub_sq_eq (hU : U ∈ unitaryGroup ι 𝕜) (hV : V ∈ unitaryGroup ι 𝕜)
    (hA : A = U * diagonal (fun i => (α i : 𝕜)) * Uᴴ)
    (hB : B = V * diagonal (fun i => (β i : 𝕜)) * Vᴴ) :
    ‖A - B‖ ^ 2 = ∑ i, ∑ j, ‖(Vᴴ * U) i j‖ ^ 2 * (α j - β i) ^ 2 := by
  have hU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  have hV' : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
  have h1 : ‖A - B‖ = ‖Vᴴ * (A - B) * U‖ := by
    rw [frobenius_norm_mul_unitary hU, ← star_eq_conjTranspose V,
      frobenius_norm_unitary_mul (Unitary.star_mem hV)]
  have h2 : Vᴴ * (A - B) * U = Vᴴ * U * diagonal (fun i => (α i : 𝕜)) -
      diagonal (fun i => (β i : 𝕜)) * (Vᴴ * U) := by
    rw [hA, hB, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · simp only [Matrix.mul_assoc]
      rw [hU', Matrix.mul_one]
    · simp only [← Matrix.mul_assoc]
      rw [hV', Matrix.one_mul]
  rw [h1, h2, frobenius_norm_sq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul]
  have : (Vᴴ * U) i j * (α j : 𝕜) - (β i : 𝕜) * (Vᴴ * U) i j =
      (Vᴴ * U) i j * ((α j - β i : ℝ) : 𝕜) := by push_cast; ring
  rw [this, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]

/-- A Hermitian matrix is diagonalized by a unitary matrix, with its eigenvalues in any given
order. -/
theorem IsHermitian.exists_unitary_diagonalization (hA : A.IsHermitian)
    (hα : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (α i : 𝕜))) :
    ∃ U ∈ unitaryGroup ι 𝕜, A = U * diagonal (fun i => (α i : 𝕜)) * Uᴴ := by
  have hroots : Multiset.map hA.eigenvalues Finset.univ.val = Multiset.map α Finset.univ.val := by
    have h1 := hA.roots_charpoly_eq_eigenvalues
    have h2 : A.charpoly.roots = Multiset.map (fun i => (α i : 𝕜)) Finset.univ.val := by
      rw [hα, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ =>
        Polynomial.X_sub_C_ne_zero _)]
      simp
    have h3 := congrArg (Multiset.map (RCLike.re : 𝕜 → ℝ)) (h1.symm.trans h2)
    simpa [Multiset.map_map, Function.comp_def] using h3
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_univ_eq hroots
  set E : Matrix ι ι 𝕜 := (hA.eigenvectorUnitary : Matrix ι ι 𝕜) with hE
  have hEu : E * Eᴴ = 1 := mem_unitaryGroup_iff.1 hA.eigenvectorUnitary.2
  have hspec : A = E * diagonal (RCLike.ofReal ∘ hA.eigenvalues) * Eᴴ := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  refine ⟨E.submatrix id σ.symm, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, hEu]
    exact submatrix_one_equiv (Equiv.refl ι)
  · have hd : diagonal (fun i => (α i : 𝕜)) =
        (diagonal (RCLike.ofReal ∘ hA.eigenvalues : ι → 𝕜)).submatrix σ.symm σ.symm := by
      rw [submatrix_diagonal_equiv]
      congr 1
      funext i
      simp [← hσ]
    rw [hd, submatrix_mul_equiv, conjTranspose_submatrix, submatrix_mul_equiv, ← hspec]
    rfl

end Matrix
