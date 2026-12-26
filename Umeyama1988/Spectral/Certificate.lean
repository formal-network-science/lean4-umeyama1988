module

public import Umeyama1988.Spectral.Perturbation
public import Umeyama1988.Spectral.Distinct
public import Umeyama1988.PermutationMatrix

/-! # Rational certificates

For the examples of the paper: a matrix `X` of approximate eigenvectors and a sequence `μ` of
approximate eigenvalues, both rational, whose residual is checked by a computation with rational
numbers, give an eigendecomposition and bounds for the entries of all of them. -/

@[expose] public section

namespace Umeyama1988

open Matrix

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The accuracy of the certificates. -/
def tol : ℚ := 1 / 10 ^ 9

/-- A Hermitian matrix with approximate eigenvectors for numbers far from each other has distinct
eigenvalues. -/
theorem exists_isEigendecomposition_of_approx {B X : Matrix (Fin n) (Fin n) 𝕜} {μ : Fin n → ℝ}
    (hB : B.IsHermitian) {g ρ κ : ℝ} (hg : ∀ i j, i ≠ j → g ≤ |μ i - μ j|) (hρ : 0 ≤ ρ)
    (hρg : 4 * ρ < g) (hκ : κ ≤ 1 / 2)
    (hres : ∀ k, ∑ i, ‖(B * X - X * diagonal fun i => (μ i : 𝕜)) i k‖ ^ 2 ≤ ρ ^ 2)
    (hlen : ∀ k, |∑ i, ‖X i k‖ ^ 2 - 1| ≤ κ) :
    ∃ (U : Matrix (Fin n) (Fin n) 𝕜) (β : Fin n → ℝ), IsEigendecomposition B U β := by
  obtain ⟨V, hV, hBV⟩ := hB.exists_unitary_diagonalization hB.charpoly_eq
  choose f hf using fun k => exists_abs_sub_le hV hBV hρ hκ (hres k) (hlen k)
  have key : ∀ k l, hB.eigenvalues (f k) = hB.eigenvalues (f l) → k = l := fun k l h => by
    by_contra hkl
    have h1 := hg k l hkl
    have h2 := abs_le.1 (hf k)
    have h3 := abs_le.1 (hf l)
    rw [h] at h2
    have h4 : |μ k - μ l| ≤ 4 * ρ := abs_le.2 ⟨by linarith [h2.2, h3.1], by linarith [h2.1, h3.2]⟩
    linarith
  have hs : Function.Surjective f :=
    Finite.surjective_of_injective fun k l h => key k l (by rw [h])
  refine exists_isEigendecomposition_of_injective hB fun i j hij => ?_
  obtain ⟨k, rfl⟩ := hs i
  obtain ⟨l, rfl⟩ := hs j
  rw [key k l hij]

/-- The gaps of a rational sequence that decreases by at least `1` at each step. -/
theorem gap_of_rat {μ : Fin n → ℚ} (h : ∀ i j, i < j → μ j + 1 ≤ μ i) :
    StrictAnti (fun i => (μ i : ℝ)) ∧ ∀ i j, i ≠ j → (1 : ℝ) ≤ |(μ i : ℝ) - μ j| := by
  have h' : ∀ i j, i < j → (μ j : ℝ) + 1 ≤ μ i := fun i j hij => by exact_mod_cast h i j hij
  refine ⟨fun i j hij => by linarith [h' i j hij], fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rw [le_abs]; left; linarith [h' i j h1]
  · rw [le_abs]; right; linarith [h' j i h1]

/-- The certificate for a real symmetric matrix with rational entries. -/
theorem real_certificate {A : Matrix (Fin n) (Fin n) ℝ} {M X : Matrix (Fin n) (Fin n) ℚ}
    {μ : Fin n → ℚ} (hM : ∀ i j, A i j = M i j) (hsymm : ∀ i j, M i j = M j i)
    (hμ : ∀ i j, i < j → μ j + 1 ≤ μ i)
    (hres : ∀ k, ∑ i, (∑ j, M i j * X j k - X i k * μ k) ^ 2 ≤ tol ^ 2)
    (hlen : ∀ k, |∑ i, X i k ^ 2 - 1| ≤ tol) :
    (∃ U α, IsEigendecomposition A U α) ∧ ∀ U α, IsEigendecomposition A U α →
      (∀ k, |α k - μ k| ≤ 1 / 10 ^ 8) ∧ ∃ s : Fin n → ℝ, (∀ k, ‖s k‖ = 1) ∧
        ∀ j k, ‖U j k * s k - X j k‖ ≤ 1 / 10 ^ 8 := by
  obtain ⟨hanti, hgap⟩ := gap_of_rat hμ
  set X' : Matrix (Fin n) (Fin n) ℝ := X.map (↑)
  have hres' : ∀ k, ∑ i, ‖(A * X' - X' * diagonal fun i => ((μ i : ℝ) : ℝ)) i k‖ ^ 2 ≤
      ((tol : ℚ) : ℝ) ^ 2 := fun k => by
    have h : ∑ i, ‖(A * X' - X' * diagonal fun i => ((μ i : ℝ) : ℝ)) i k‖ ^ 2 =
        ((∑ i, (∑ j, M i j * X j k - X i k * μ k) ^ 2 : ℚ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.mul_apply, Real.norm_eq_abs, sq_abs]
      simp [X', hM]
    rw [h]
    exact_mod_cast hres k
  have hlen' : ∀ k, |∑ i, ‖X' i k‖ ^ 2 - 1| ≤ ((tol : ℚ) : ℝ) := fun k => by
    have h : |∑ i, ‖X' i k‖ ^ 2 - 1| = ((|∑ i, X i k ^ 2 - 1| : ℚ) : ℝ) := by
      push_cast
      simp only [X', Matrix.map_apply, Real.norm_eq_abs, sq_abs]
    rw [h]
    exact_mod_cast hlen k
  have hherm : A.IsHermitian := by
    ext i j
    simp [hM, hsymm i j]
  have ht : ((tol : ℚ) : ℝ) = 1 / 10 ^ 9 := by norm_num [tol]
  refine ⟨exists_isEigendecomposition_of_approx hherm hgap (by rw [ht]; positivity)
    (by rw [ht]; norm_num) (by rw [ht]; norm_num) hres' hlen', fun U α hU => ?_⟩
  obtain ⟨h1, s, hs, h2⟩ := hU.approx hanti hgap (by rw [ht]; positivity) (by rw [ht]; norm_num)
    (by rw [ht]; norm_num) hres' hlen'
  refine ⟨fun k => (h1 k).trans (by rw [ht]; norm_num), s, hs, fun j k => ?_⟩
  exact (h2 j k).trans (by rw [ht]; norm_num)

/-- The certificate for a Hermitian matrix `S + i N`, with approximate eigenvectors `X + i Y`. -/
theorem complex_certificate {A : Matrix (Fin n) (Fin n) ℂ} {S N X Y : Matrix (Fin n) (Fin n) ℚ}
    {μ : Fin n → ℚ} (hA : ∀ i j, A i j = ⟨S i j, N i j⟩) (hherm : A.IsHermitian)
    (hμ : ∀ i j, i < j → μ j + 1 ≤ μ i)
    (hres : ∀ k, ∑ i, ((∑ j, (S i j * X j k - N i j * Y j k) - X i k * μ k) ^ 2 +
      (∑ j, (S i j * Y j k + N i j * X j k) - Y i k * μ k) ^ 2) ≤ tol ^ 2)
    (hlen : ∀ k, |∑ i, (X i k ^ 2 + Y i k ^ 2) - 1| ≤ tol) :
    (∃ U α, IsEigendecomposition A U α) ∧ ∀ U α, IsEigendecomposition A U α →
      (∀ k, |α k - μ k| ≤ 1 / 10 ^ 8) ∧ ∃ s : Fin n → ℂ, (∀ k, ‖s k‖ = 1) ∧
        ∀ j k, ‖U j k * s k - ⟨X j k, Y j k⟩‖ ≤ 1 / 10 ^ 8 := by
  obtain ⟨hanti, hgap⟩ := gap_of_rat hμ
  set X' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => ⟨X i j, Y i j⟩
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  have hres' : ∀ k, ∑ i, ‖(A * X' - X' * diagonal fun i => ((μ i : ℝ) : ℂ)) i k‖ ^ 2 ≤
      ((tol : ℚ) : ℝ) ^ 2 := fun k => by
    have h : ∑ i, ‖(A * X' - X' * diagonal fun i => ((μ i : ℝ) : ℂ)) i k‖ ^ 2 =
        ((∑ i, ((∑ j, (S i j * X j k - N i j * Y j k) - X i k * μ k) ^ 2 +
          (∑ j, (S i j * Y j k + N i j * X j k) - Y i k * μ k) ^ 2) : ℚ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsq, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.mul_apply, Complex.sub_re,
        Complex.sub_im, Complex.re_sum, Complex.im_sum]
      simp [X', hA]
    rw [h]
    exact_mod_cast hres k
  have hlen' : ∀ k, |∑ i, ‖X' i k‖ ^ 2 - 1| ≤ ((tol : ℚ) : ℝ) := fun k => by
    have h : |∑ i, ‖X' i k‖ ^ 2 - 1| = ((|∑ i, (X i k ^ 2 + Y i k ^ 2) - 1| : ℚ) : ℝ) := by
      push_cast
      simp [X', hsq]
    rw [h]
    exact_mod_cast hlen k
  have ht : ((tol : ℚ) : ℝ) = 1 / 10 ^ 9 := by norm_num [tol]
  refine ⟨exists_isEigendecomposition_of_approx hherm hgap (by rw [ht]; positivity)
    (by rw [ht]; norm_num) (by rw [ht]; norm_num) hres' hlen', fun U α hU => ?_⟩
  obtain ⟨h1, s, hs, h2⟩ := hU.approx hanti hgap (by rw [ht]; positivity) (by rw [ht]; norm_num)
    (by rw [ht]; norm_num) hres' hlen'
  refine ⟨fun k => (h1 k).trans (by rw [ht]; norm_num), s, hs, fun j k => ?_⟩
  exact (h2 j k).trans (by rw [ht]; norm_num)

/-- If `Ū_G` and `Ū_H` are close to `Y_G` and `Y_H`, then `Ū_H Ū_Gᵀ` is close to `Y_H Y_Gᵀ`. -/
theorem abs_mul_transpose_sub_le {UG UH : Matrix (Fin 4) (Fin 4) 𝕜}
    (hG : UG ∈ unitaryGroup (Fin 4) 𝕜) (hH : UH ∈ unitaryGroup (Fin 4) 𝕜)
    {YG YH : Matrix (Fin 4) (Fin 4) ℚ} (h1 : ∀ j k, |‖UG j k‖ - YG j k| ≤ 2 / 10 ^ 8)
    (h2 : ∀ j k, |‖UH j k‖ - YH j k| ≤ 2 / 10 ^ 8) (i j : Fin 4) :
    |(absMatrix UH * (absMatrix UG)ᵀ) i j - ((∑ k, YH i k * YG j k : ℚ) : ℝ)| ≤ 2 / 10 ^ 7 := by
  have hle : ∀ {U : Matrix (Fin 4) (Fin 4) 𝕜}, U ∈ unitaryGroup (Fin 4) 𝕜 → ∀ j k, ‖U j k‖ ≤ 1 :=
    fun {U} hU j k => by
      have h3 := sum_norm_sq_row_of_mem_unitaryGroup hU j
      have h4 := Finset.single_le_sum (f := fun i => ‖U j i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ k)
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h4.trans h3.le)
  have h5 : ∀ k, |‖UH i k‖ * ‖UG j k‖ - YH i k * YG j k| ≤ 5 / 10 ^ 8 := fun k => by
    have h6 : ‖UH i k‖ * ‖UG j k‖ - YH i k * YG j k =
        ‖UH i k‖ * (‖UG j k‖ - YG j k) + (‖UH i k‖ - YH i k) * ‖UG j k‖ -
          (‖UH i k‖ - YH i k) * (‖UG j k‖ - YG j k) := by ring
    have h7 : |‖UH i k‖ * (‖UG j k‖ - YG j k)| ≤ 1 * (2 / 10 ^ 8) := by
      rw [abs_mul, abs_norm]
      exact mul_le_mul (hle hH i k) (h1 j k) (abs_nonneg _) zero_le_one
    have h8 : |(‖UH i k‖ - YH i k) * ‖UG j k‖| ≤ 2 / 10 ^ 8 * 1 := by
      rw [abs_mul, abs_norm]
      exact mul_le_mul (h2 i k) (hle hG j k) (norm_nonneg _) (by positivity)
    have h9 : |(‖UH i k‖ - YH i k) * (‖UG j k‖ - YG j k)| ≤ 2 / 10 ^ 8 * (2 / 10 ^ 8) := by
      rw [abs_mul]
      exact mul_le_mul (h2 i k) (h1 j k) (abs_nonneg _) (by positivity)
    rw [h6]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h7 h8)) h9).trans ?_)
    norm_num
  push_cast
  simp only [absMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h5 k).trans ?_)
  norm_num

/-- If `Ū_H Ū_Gᵀ` is close to `Z`, and `Φ₀` maximizes the sum of the corresponding entries of `Z` by a
sufficient margin, then the method returns `Φ₀` only. -/
theorem isMethodOutput_iff_of_close {UG UH : Matrix (Fin 4) (Fin 4) 𝕜}
    {Z : Matrix (Fin 4) (Fin 4) ℚ}
    (h : ∀ i j, |(absMatrix UH * (absMatrix UG)ᵀ) i j - Z i j| ≤ 2 / 10 ^ 7)
    {Φ₀ : Equiv.Perm (Fin 4)}
    (hZ : ∀ Φ : Equiv.Perm (Fin 4), Φ ≠ Φ₀ → ∑ j, Z (Φ j) j + 1 / 10 ^ 5 ≤ ∑ j, Z (Φ₀ j) j)
    (Φ : Equiv.Perm (Fin 4)) : IsMethodOutput UG UH Φ ↔ Φ = Φ₀ := by
  have key : ∀ Ψ : Equiv.Perm (Fin 4),
      |matchingTrace UG UH Ψ - ((∑ j, Z (Ψ j) j : ℚ) : ℝ)| ≤ 8 / 10 ^ 7 := fun Ψ => by
    have h1 := trace_transpose_permutationMatrix_mul (𝕜 := ℝ) Ψ (absMatrix UH * (absMatrix UG)ᵀ)
    rw [matchingTrace, h1]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h _ j).trans ?_)
    norm_num
  have hlt : ∀ Ψ, Ψ ≠ Φ₀ → matchingTrace UG UH Ψ < matchingTrace UG UH Φ₀ := fun Ψ hΨ => by
    have h1 := (abs_le.1 (key Ψ)).2
    have h2 := (abs_le.1 (key Φ₀)).1
    have h3 : ((∑ j, Z (Ψ j) j : ℚ) : ℝ) + 1 / 10 ^ 5 ≤ ((∑ j, Z (Φ₀ j) j : ℚ) : ℝ) := by
      have h4 := (Rat.cast_le (K := ℝ)).2 (hZ Ψ hΨ)
      push_cast at h4 ⊢
      exact h4
    norm_num at h1 h2 h3 ⊢
    linarith
  constructor
  · intro h1
    by_contra h2
    exact absurd (h1 Φ₀) (not_le.2 (hlt Φ h2))
  · rintro rfl Ψ
    by_cases h1 : Ψ = Φ
    · rw [h1]
    · exact (hlt Ψ h1).le

end Umeyama1988
