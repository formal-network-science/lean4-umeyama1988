module

public import Umeyama1988.Spectral.Minimum

/-! # Approximate eigenvectors

If the columns of a matrix `X` are almost unit vectors, `B X` is close to `X diag(μ)`, and the numbers
`μ₁ > … > μₙ` are far from each other, then `μ` is close to the eigenvalues of `B`, and the columns of `X`
are close to its eigenvectors, up to factors of absolute value `1`. This gives the bounds for nearly
isomorphic graphs (Section III-A) and the numerical values of the examples (Sections III-B and
IV-B). -/

@[expose] public section

namespace Umeyama1988

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- A unitary matrix preserves the length of each column. -/
theorem sum_norm_sq_col_unitary_mul {V : Matrix (Fin n) (Fin n) 𝕜}
    (hV : V ∈ unitaryGroup (Fin n) 𝕜) (R : Matrix (Fin n) (Fin n) 𝕜) (k : Fin n) :
    ∑ i, ‖(V * R) i k‖ ^ 2 = ∑ i, ‖R i k‖ ^ 2 := by
  have key : ∀ M : Matrix (Fin n) (Fin n) 𝕜, ((∑ i, ‖M i k‖ ^ 2 : ℝ) : 𝕜) = (Mᴴ * M) k k := fun M => by
    simp [Matrix.mul_apply, RCLike.conj_mul]
  refine RCLike.ofReal_injective (K := 𝕜) ?_
  rw [key, key, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ,
    ← star_eq_conjTranspose V, mem_unitaryGroup_iff'.1 hV, Matrix.one_mul]

/-- A sequence of `n` indices that is strictly increasing is the identity. -/
theorem eq_self_of_strictMono {f : Fin n → Fin n} (hf : StrictMono f) (k : Fin n) : f k = k := by
  have h : ∀ e : Fin n ≃o Fin n, e = OrderIso.refl _ := fun e => Subsingleton.elim _ _
  have hs : Function.Surjective f := Finite.surjective_of_injective hf.injective
  have := DFunLike.congr_fun (h (StrictMono.orderIsoOfSurjective f hf hs)) k
  simpa using this

section Residual

variable {B U X : Matrix (Fin n) (Fin n) 𝕜} {β μ : Fin n → ℝ} {ρ κ : ℝ}

/-- The columns of `B X - X diag(μ)`, in the basis of the eigenvectors of `B`. -/
theorem sum_sq_mul_norm_sq_le (hU : U ∈ unitaryGroup (Fin n) 𝕜)
    (hB : B = U * diagonal (fun i => (β i : 𝕜)) * Uᴴ) {k : Fin n}
    (hres : ∑ i, ‖(B * X - X * diagonal fun i => (μ i : 𝕜)) i k‖ ^ 2 ≤ ρ ^ 2) :
    ∑ i, (β i - μ k) ^ 2 * ‖(Uᴴ * X) i k‖ ^ 2 ≤ ρ ^ 2 := by
  have h1 : Uᴴ * (B * X - X * diagonal fun i => (μ i : 𝕜)) =
      diagonal (fun i => (β i : 𝕜)) * (Uᴴ * X) - Uᴴ * X * diagonal fun i => (μ i : 𝕜) := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Uᴴ X]
    congr 1
    rw [hB, Matrix.mul_assoc U, Matrix.mul_assoc U, ← Matrix.mul_assoc Uᴴ,
      ← star_eq_conjTranspose U, mem_unitaryGroup_iff'.1 hU, Matrix.one_mul, Matrix.mul_assoc]
  refine le_trans (le_of_eq ?_) hres
  rw [← sum_norm_sq_col_unitary_mul (Unitary.star_mem hU), star_eq_conjTranspose, h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : (diagonal (fun i => (β i : 𝕜)) * (Uᴴ * X) - Uᴴ * X * diagonal fun i => (μ i : 𝕜)) i k =
      ((β i - μ k : ℝ) : 𝕜) * (Uᴴ * X) i k := by
    rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    push_cast
    ring
  rw [h2, norm_mul, mul_pow, RCLike.norm_ofReal, sq_abs]

/-- A number `μₖ` with an approximate eigenvector is close to an eigenvalue. -/
theorem exists_abs_sub_le (hU : U ∈ unitaryGroup (Fin n) 𝕜)
    (hB : B = U * diagonal (fun i => (β i : 𝕜)) * Uᴴ) (hρ : 0 ≤ ρ) (hκ : κ ≤ 1 / 2) {k : Fin n}
    (hres : ∑ i, ‖(B * X - X * diagonal fun i => (μ i : 𝕜)) i k‖ ^ 2 ≤ ρ ^ 2)
    (hlen : |∑ i, ‖X i k‖ ^ 2 - 1| ≤ κ) : ∃ i, |β i - μ k| ≤ 2 * ρ := by
  have hres' := sum_sq_mul_norm_sq_le hU hB hres
  have hlen' : |∑ i, ‖(Uᴴ * X) i k‖ ^ 2 - 1| ≤ κ := by
    rwa [← star_eq_conjTranspose, sum_norm_sq_col_unitary_mul (Unitary.star_mem hU)]
  set W := Uᴴ * X
  by_contra! hc
  have h1 : (2 * ρ) ^ 2 * ∑ i, ‖W i k‖ ^ 2 ≤ ρ ^ 2 := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => ?_).trans hres'
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [← sq_abs (β i - μ k)]
    exact pow_le_pow_left₀ (by positivity) (hc i).le 2
  have h2 := abs_le.1 hlen'
  have h3 : 1 / 2 ≤ ∑ i, ‖W i k‖ ^ 2 := by linarith [h2.1]
  rcases hρ.eq_or_lt with h0 | h0
  · subst h0
    have h4 : ∀ i, W i k = 0 := fun i => by
      have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1
        (le_antisymm (hres'.trans (by simp)) (by positivity)) i (Finset.mem_univ i)
      have h6 := hc i
      simp only [mul_zero, abs_pos] at h6
      rcases mul_eq_zero.1 h5 with h7 | h7
      · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h7) h6
      · simpa using h7
    simp [h4] at h3
    linarith
  · nlinarith [sq_pos_of_pos h0]

end Residual

/-- **Approximate eigenvectors.** Let `B` have the eigendecomposition `(U, β)`, let the numbers `μ` be
decreasing and at a distance at least `g` from each other, let every column of `B X - X diag(μ)` have
length at most `ρ`, with `4 ρ < g`, and let the squares of the lengths of the columns of `X` be within
`κ ≤ 1/2` of `1`. Then `|βₖ - μₖ| ≤ 2 ρ`, and the entries of `X` are within `3 ρ / g + κ` of those of
`U S`, for a diagonal matrix `S` of numbers of absolute value `1`. -/
theorem IsEigendecomposition.approx {B U X : Matrix (Fin n) (Fin n) 𝕜} {β μ : Fin n → ℝ}
    (hB : IsEigendecomposition B U β) {g ρ κ : ℝ} (hμ : StrictAnti μ)
    (hg : ∀ i j, i ≠ j → g ≤ |μ i - μ j|) (hρ : 0 ≤ ρ) (hρg : 4 * ρ < g) (hκ : κ ≤ 1 / 2)
    (hres : ∀ k, ∑ i, ‖(B * X - X * diagonal fun i => (μ i : 𝕜)) i k‖ ^ 2 ≤ ρ ^ 2)
    (hlen : ∀ k, |∑ i, ‖X i k‖ ^ 2 - 1| ≤ κ) :
    (∀ k, |β k - μ k| ≤ 2 * ρ) ∧
      ∃ s : Fin n → 𝕜, (∀ k, ‖s k‖ = 1) ∧ ∀ j k, ‖U j k * s k - X j k‖ ≤ 3 * ρ / g + κ := by
  have hg0 : 0 < g := by linarith
  have hres' := fun k => sum_sq_mul_norm_sq_le hB.unitary hB.eq (hres k)
  have hlen' : ∀ k, |∑ i, ‖(Uᴴ * X) i k‖ ^ 2 - 1| ≤ κ := fun k => by
    rw [← star_eq_conjTranspose, sum_norm_sq_col_unitary_mul (Unitary.star_mem hB.unitary)]
    exact hlen k
  have hex := fun k => exists_abs_sub_le hB.unitary hB.eq hρ hκ (hres k) (hlen k)
  set W := Uᴴ * X with hW
  have hXW : X = U * W := by rw [hW, ← Matrix.mul_assoc, hB.mul_conjTranspose, Matrix.one_mul]
  choose f hf using hex
  have hfmono : StrictMono f := fun k l hkl => by
    have h1 := hg k l hkl.ne
    rw [abs_of_pos (sub_pos.2 (hμ hkl))] at h1
    have h2 := abs_le.1 (hf k)
    have h3 := abs_le.1 (hf l)
    exact hB.strictAnti.lt_iff_gt.1 (by linarith [h2.1, h3.2])
  have hβ : ∀ k, |β k - μ k| ≤ 2 * ρ := fun k => by
    have := hf k
    rwa [eq_self_of_strictMono hfmono k] at this
  refine ⟨hβ, ?_⟩
  -- the matrix `W` is almost diagonal
  have hoff : ∀ k, ∑ i ∈ Finset.univ.erase k, ‖W i k‖ ^ 2 ≤ (2 * ρ / g) ^ 2 := fun k => by
    have h1 : (g / 2) ^ 2 * ∑ i ∈ Finset.univ.erase k, ‖W i k‖ ^ 2 ≤ ρ ^ 2 := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun i hi => ?_) ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset k Finset.univ) fun i _ _ => by positivity).trans (hres' k))
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (β i - μ k)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      have h2 := hg i k (Finset.ne_of_mem_erase hi)
      have h3 : |μ i - μ k| ≤ |β i - μ k| + |β i - μ i| := by
        rw [abs_sub_comm (β i) (μ i), add_comm]
        exact abs_sub_le _ _ _
      linarith [hβ i]
    have h2 : (2 * ρ / g) ^ 2 = ρ ^ 2 / (g / 2) ^ 2 := by field_simp
    rw [h2, le_div_iff₀ (by positivity)]
    linarith
  have hsplit : ∀ k, ∑ i, ‖W i k‖ ^ 2 = ‖W k k‖ ^ 2 + ∑ i ∈ Finset.univ.erase k, ‖W i k‖ ^ 2 :=
    fun k => (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  have hr0 : 0 ≤ ρ / g := by positivity
  have hr1 : ρ / g < 1 / 4 := by rw [div_lt_iff₀ hg0]; linarith
  have h2r : 2 * ρ / g = 2 * (ρ / g) := by ring
  have hdiag : ∀ k, |‖W k k‖ - 1| ≤ ρ / g + κ := fun k => by
    have h1 := abs_le.1 (hlen' k)
    have h2 := hoff k
    have h3 : 0 ≤ ∑ i ∈ Finset.univ.erase k, ‖W i k‖ ^ 2 := by positivity
    rw [hsplit, ] at h1
    rw [h2r] at h2
    have h4 := norm_nonneg (W k k)
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2]
  have hne : ∀ k, W k k ≠ 0 := fun k h0 => by
    have h1 := abs_le.1 (hdiag k)
    rw [h0, norm_zero] at h1
    linarith [h1.1]
  refine ⟨fun k => W k k / (‖W k k‖ : 𝕜), fun k => ?_, fun j k => ?_⟩
  · rw [norm_div, RCLike.norm_ofReal, abs_norm, div_self (norm_ne_zero_iff.2 (hne k))]
  · have h1 : X j k = U j k * W k k + ∑ i ∈ Finset.univ.erase k, U j i * W i k := by
      conv_lhs => rw [hXW, Matrix.mul_apply]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    have h2 : ‖∑ i ∈ Finset.univ.erase k, U j i * W i k‖ ≤ 2 * ρ / g := by
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul]
      have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase k) (fun i => ‖U j i‖)
        fun i => ‖W i k‖
      have h4 : ∑ i ∈ Finset.univ.erase k, ‖U j i‖ ^ 2 ≤ 1 := by
        rw [← sum_norm_sq_row_of_mem_unitaryGroup hB.unitary j]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset k Finset.univ)
          fun i _ _ => by positivity
      refine le_of_sq_le_sq ?_ (by positivity)
      calc _ ≤ _ := h3
        _ ≤ 1 * (2 * ρ / g) ^ 2 := mul_le_mul h4 (hoff k) (by positivity) zero_le_one
        _ = _ := one_mul _
    have h3 : U j k * (W k k / (‖W k k‖ : 𝕜)) - U j k * W k k =
        U j k * (W k k / (‖W k k‖ : 𝕜)) * ((1 - ‖W k k‖ : ℝ) : 𝕜) := by
      have : (‖W k k‖ : 𝕜) ≠ 0 := by simpa using hne k
      push_cast
      field_simp
    have h4 : ‖U j k * (W k k / (‖W k k‖ : 𝕜)) - U j k * W k k‖ ≤ ρ / g + κ := by
      rw [h3, norm_mul, norm_mul, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_norm,
        div_self (norm_ne_zero_iff.2 (hne k)), mul_one, abs_sub_comm]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (hdiag k)
      have h5 := sum_norm_sq_row_of_mem_unitaryGroup hB.unitary j
      have h6 := Finset.single_le_sum (f := fun i => ‖U j i‖ ^ 2) (fun i _ => by positivity)
        (Finset.mem_univ k)
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 (h6.trans h5.le)
    calc ‖U j k * (W k k / (‖W k k‖ : 𝕜)) - X j k‖
        = ‖(U j k * (W k k / (‖W k k‖ : 𝕜)) - U j k * W k k) -
            ∑ i ∈ Finset.univ.erase k, U j i * W i k‖ := by rw [h1]; congr 1; ring
      _ ≤ (ρ / g + κ) + 2 * ρ / g := (norm_sub_le _ _).trans (add_le_add h4 h2)
      _ = _ := by ring

end Umeyama1988
