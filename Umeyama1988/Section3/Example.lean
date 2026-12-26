module

public import Umeyama1988.Examples.Basic

/-! # Section III-B: the example of undirected graphs

Equations (25) to (32). The eigendecompositions are certified by rational approximations to twelve
decimals; the printed tables are rounded to three. -/

@[expose] public section

namespace Umeyama1988

open Matrix

/-- Equation (25): the adjacency matrix of `G`. -/
def exampleAG : Matrix (Fin 4) (Fin 4) ℤ := !![0, 5, 8, 6; 5, 0, 5, 1; 8, 5, 0, 2; 6, 1, 2, 0]

/-- Equation (26): the adjacency matrix of `H`. -/
def exampleAH : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 8, 4; 1, 0, 5, 2; 8, 5, 0, 5; 4, 2, 5, 0]

/-- The approximate eigenvalues of `A_G`, times `10¹²`. -/
def muG : Fin 4 → ℤ := ![14248813750442, -279975829892, -4824707889949, -9144130030602]

/-- The approximate eigenvalues of `A_H`, times `10¹²`. -/
def muH : Fin 4 → ℤ := ![13256659617457, -774428627114, -3434142851892, -9048088138452]

/-- The approximate eigenvectors of `A_G`, times `10¹²`. -/
def vecG : Matrix (Fin 4) (Fin 4) ℤ :=
  !![614196188293, 140917675246, -182221217174, -754785187388;
    433647283269, -527568646116, 726203372622, 79057061301;
    548388177747, -269985505808, -581992073430, 536342669966;
    366037542484, 793045622327, 317347311424, 369304538736]

/-- The approximate eigenvectors of `A_H`, times `10¹²`. -/
def vecH : Matrix (Fin 4) (Fin 4) ℤ :=
  !![538342764413, -435817488866, -424662853190, -583019421223;
    343896740934, 880081120965, -18467437623, -326881027048;
    624214251499, 25543265304, -250327497590, 739621696392;
    449754008103, -186729425955, 869860080023, -78720358607]

variable {A UG UH : Matrix (Fin 4) (Fin 4) ℝ} {α β : Fin 4 → ℝ}

theorem certificate_exampleAG (hA : ∀ i j, A i j = exampleAG i j) :
    (∃ U α, IsEigendecomposition A U α) ∧ ∀ U α, IsEigendecomposition A U α →
      (∀ k, |α k - scaledVec muG k| ≤ 1 / 10 ^ 8) ∧ ∃ s : Fin 4 → ℝ, (∀ k, ‖s k‖ = 1) ∧
        ∀ j k, ‖U j k * s k - scaled vecG j k‖ ≤ 1 / 10 ^ 8 :=
  real_certificate (M := ofInt exampleAG) (fun i j => by simp [hA, ofInt])
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem certificate_exampleAH (hA : ∀ i j, A i j = exampleAH i j) :
    (∃ U α, IsEigendecomposition A U α) ∧ ∀ U α, IsEigendecomposition A U α →
      (∀ k, |α k - scaledVec muH k| ≤ 1 / 10 ^ 8) ∧ ∃ s : Fin 4 → ℝ, (∀ k, ‖s k‖ = 1) ∧
        ∀ j k, ‖U j k * s k - scaled vecH j k‖ ≤ 1 / 10 ^ 8 :=
  real_certificate (M := ofInt exampleAH) (fun i j => by simp [hA, ofInt])
    (fun i j => by fin_cases i <;> fin_cases j <;> rfl)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- From approximate eigenvectors to a rounded table: some eigendecomposition agrees with it. -/
theorem exists_table_of_certificate {A : Matrix (Fin 4) (Fin 4) ℝ} {μ l : Fin 4 → ℚ}
    {X T : Matrix (Fin 4) (Fin 4) ℚ}
    (h : (∃ U α, IsEigendecomposition A U α) ∧ ∀ U α, IsEigendecomposition A U α →
      (∀ k, |α k - μ k| ≤ 1 / 10 ^ 8) ∧ ∃ s : Fin 4 → ℝ, (∀ k, ‖s k‖ = 1) ∧
        ∀ j k, ‖U j k * s k - X j k‖ ≤ 1 / 10 ^ 8)
    (hl : ∀ k, |μ k - l k| ≤ 5 / 10 ^ 3 - 1 / 10 ^ 8)
    (hT : ∀ j k, |X j k - T j k| ≤ 5 / 10 ^ 4 - 1 / 10 ^ 8) :
    ∃ U α, IsEigendecomposition A U α ∧ (∀ k, |α k - l k| ≤ 5 / 10 ^ 3) ∧
      ∀ j k, |U j k - T j k| ≤ 5 / 10 ^ 4 := by
  obtain ⟨⟨U, α, hU⟩, h1⟩ := h
  obtain ⟨h2, s, hs, h3⟩ := h1 U α hU
  refine ⟨_, α, hU.mul_diagonal hs, fun k => ?_, fun j k => ?_⟩
  · have h4 := (Rat.cast_le (K := ℝ)).2 (hl k)
    push_cast at h4
    linarith [abs_sub_le (α k) (μ k : ℝ) (l k), h2 k]
  · have h4 := (Rat.cast_le (K := ℝ)).2 (hT j k)
    push_cast at h4
    rw [Matrix.mul_diagonal]
    have h5 := h3 j k
    rw [Real.norm_eq_abs] at h5
    linarith [abs_sub_le (U j k * s k) (X j k : ℝ) (T j k)]

/-- **Equation (27)** (`eq:27`): the eigendecomposition of `A_G`, to the printed decimals. The third
eigenvalue is printed `-4.83`; it is `-4.8247…`. -/
theorem equation27 (hA : ∀ i j, A i j = exampleAG i j) :
    ∃ U α, IsEigendecomposition A U α ∧
      (∀ k, |α k - ((![14.25, -0.28, -4.82, -9.14] k : ℚ) : ℝ)| ≤ 5 / 10 ^ 3) ∧
      ∀ j k, |U j k - ((!![0.614, 0.141, -0.182, -0.755; 0.434, -0.528, 0.726, 0.079;
        0.548, -0.270, -0.582, 0.536; 0.366, 0.793, 0.317, 0.369] j k : ℚ) : ℝ)| ≤ 5 / 10 ^ 4 :=
  exists_table_of_certificate (certificate_exampleAG hA) (by decide +kernel) (by decide +kernel)

/-- **Equation (28)** (`eq:28`): the eigendecomposition of `A_H`, to the printed decimals. -/
theorem equation28 (hA : ∀ i j, A i j = exampleAH i j) :
    ∃ U α, IsEigendecomposition A U α ∧
      (∀ k, |α k - ((![13.26, -0.77, -3.43, -9.05] k : ℚ) : ℝ)| ≤ 5 / 10 ^ 3) ∧
      ∀ j k, |U j k - ((!![0.538, -0.436, -0.425, -0.583; 0.344, 0.880, -0.018, -0.327;
        0.624, 0.026, -0.250, 0.740; 0.450, -0.187, 0.870, -0.079] j k : ℚ) : ℝ)| ≤ 5 / 10 ^ 4 :=
  exists_table_of_certificate (certificate_exampleAH hA) (by decide +kernel) (by decide +kernel)

/-- The approximation of `Ū`, for all eigendecompositions. -/
theorem abs_norm_sub_le_of_certificate {U X : Matrix (Fin 4) (Fin 4) ℝ} {Y : Matrix (Fin 4) (Fin 4) ℚ}
    {s : Fin 4 → ℝ} (hs : ∀ k, ‖s k‖ = 1) (h : ∀ j k, ‖U j k * s k - X j k‖ ≤ 1 / 10 ^ 8)
    (hY : ∀ j k, |X j k| = Y j k) (j k : Fin 4) : |‖U j k‖ - Y j k| ≤ 2 / 10 ^ 8 := by
  have h1 := (abs_norm_sub_norm_le (U j k * s k) (X j k)).trans (h j k)
  rw [norm_mul, hs, mul_one, Real.norm_eq_abs (X j k), hY] at h1
  exact h1.trans (by norm_num)

/-- The approximation of `Ū_G`. -/
def absG : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => |scaled vecG i j|

/-- The approximation of `Ū_H`. -/
def absH : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => |scaled vecH i j|

theorem abs_norm_sub_absG_le (hA : ∀ i j, A i j = exampleAG i j) (hU : IsEigendecomposition A UG α)
    (j k : Fin 4) : |‖UG j k‖ - absG j k| ≤ 2 / 10 ^ 8 := by
  obtain ⟨-, s, hs, h⟩ := (certificate_exampleAG hA).2 UG α hU
  exact abs_norm_sub_le_of_certificate (X := (scaled vecG).map (↑)) hs h
    (fun j k => by simp [absG]) j k

theorem abs_norm_sub_absH_le (hA : ∀ i j, A i j = exampleAH i j) (hU : IsEigendecomposition A UH β)
    (j k : Fin 4) : |‖UH j k‖ - absH j k| ≤ 2 / 10 ^ 8 := by
  obtain ⟨-, s, hs, h⟩ := (certificate_exampleAH hA).2 UH β hU
  exact abs_norm_sub_le_of_certificate (X := (scaled vecH).map (↑)) hs h
    (fun j k => by simp [absH]) j k

/-- **Equation (29)** (`eq:29`): `Ū_G`, to the printed decimals. -/
theorem equation29 (hA : ∀ i j, A i j = exampleAG i j) (hU : IsEigendecomposition A UG α)
    (j k : Fin 4) :
    |absMatrix UG j k - ((!![0.614, 0.141, 0.182, 0.755; 0.434, 0.528, 0.726, 0.079;
      0.548, 0.270, 0.582, 0.536; 0.366, 0.793, 0.317, 0.369] j k : ℚ) : ℝ)| ≤ 5 / 10 ^ 4 := by
  refine abs_sub_table_le (abs_norm_sub_absG_le hA hU j k) ?_
  have h : ∀ j k, |absG j k - (!![0.614, 0.141, 0.182, 0.755; 0.434, 0.528, 0.726, 0.079;
      0.548, 0.270, 0.582, 0.536; 0.366, 0.793, 0.317, 0.369] : Matrix (Fin 4) (Fin 4) ℚ) j k| ≤
      5 / 10 ^ 4 - 2 / 10 ^ 8 := by decide +kernel
  exact ((Rat.cast_le (K := ℝ)).2 (h j k)).trans (by push_cast; rfl)

/-- **Equation (30)** (`eq:30`): `Ū_H`, to the printed decimals. -/
theorem equation30 (hA : ∀ i j, A i j = exampleAH i j) (hU : IsEigendecomposition A UH β)
    (j k : Fin 4) :
    |absMatrix UH j k - ((!![0.538, 0.436, 0.425, 0.583; 0.344, 0.880, 0.018, 0.327;
      0.624, 0.026, 0.250, 0.740; 0.450, 0.187, 0.870, 0.079] j k : ℚ) : ℝ)| ≤ 5 / 10 ^ 4 := by
  refine abs_sub_table_le (abs_norm_sub_absH_le hA hU j k) ?_
  have h : ∀ j k, |absH j k - (!![0.538, 0.436, 0.425, 0.583; 0.344, 0.880, 0.018, 0.327;
      0.624, 0.026, 0.250, 0.740; 0.450, 0.187, 0.870, 0.079] : Matrix (Fin 4) (Fin 4) ℚ) j k| ≤
      5 / 10 ^ 4 - 2 / 10 ^ 8 := by decide +kernel
  exact ((Rat.cast_le (K := ℝ)).2 (h j k)).trans (by push_cast; rfl)

/-- The approximation of `Ū_H Ū_Gᵀ`. -/
def prodUndirected : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => ∑ k, absH i k * absG j k

theorem abs_sub_prodUndirected_le {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, A i j = exampleAG i j) (hB : ∀ i j, B i j = exampleAH i j)
    (hG : IsEigendecomposition A UG α) (hH : IsEigendecomposition B UH β) (i j : Fin 4) :
    |(absMatrix UH * (absMatrix UG)ᵀ) i j - prodUndirected i j| ≤ 2 / 10 ^ 7 :=
  abs_mul_transpose_sub_le hG.unitary hH.unitary (abs_norm_sub_absG_le hA hG)
    (abs_norm_sub_absH_le hB hH) i j

/-- **Equation (31)** (`eq:31`): `Ū_H Ū_Gᵀ`, to the printed decimals. -/
theorem equation31 {A B : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, A i j = exampleAG i j) (hB : ∀ i j, B i j = exampleAH i j)
    (hG : IsEigendecomposition A UG α) (hH : IsEigendecomposition B UH β) (i j : Fin 4) :
    |(absMatrix UH * (absMatrix UG)ᵀ) i j -
      ((!![0.909, 0.818, 0.973, 0.893; 0.585, 0.653, 0.612, 0.950;
        0.991, 0.524, 0.892, 0.601; 0.520, 0.931, 0.846, 0.618] i j : ℚ) : ℝ)| ≤ 5 / 10 ^ 4 := by
  refine abs_sub_table_le (abs_sub_prodUndirected_le hA hB hG hH i j) ?_
  have h : ∀ i j, |prodUndirected i j - (!![0.909, 0.818, 0.973, 0.893; 0.585, 0.653, 0.612, 0.950;
      0.991, 0.524, 0.892, 0.601; 0.520, 0.931, 0.846, 0.618] : Matrix (Fin 4) (Fin 4) ℚ) i j| ≤
      5 / 10 ^ 4 - 2 / 10 ^ 7 := by decide +kernel
  exact ((Rat.cast_le (K := ℝ)).2 (h i j)).trans (by push_cast; rfl)

/-- **Equation (32)** (`eq:32`): the permutation matrix that the paper prints is that of the matching
`matchingUndirected`. -/
theorem equation32 : permutationMatrix ℝ matchingUndirected =
    !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [permutationMatrix, matchingUndirected]

/-- **The example of Section III-B** (`ex:undirected`): both adjacency matrices have distinct
eigenvalues, and the matching that sends the nodes `1, 2, 3, 4` of `G` to the nodes `3, 4, 1, 2` of `H`
is the only one that the method returns and the only optimum one. -/
theorem example_undirected (G H : WeightedGraph 4)
    (hG : G.adjacency = !![0, 5, 8, 6; 5, 0, 5, 1; 8, 5, 0, 2; 6, 1, 2, 0])
    (hH : H.adjacency = !![0, 1, 8, 4; 1, 0, 5, 2; 8, 5, 0, 5; 4, 2, 5, 0]) :
    (∃ UG α, IsEigendecomposition G.adjacency UG α) ∧
    (∃ UH β, IsEigendecomposition H.adjacency UH β) ∧
    (∀ UG α UH β, IsEigendecomposition G.adjacency UG α → IsEigendecomposition H.adjacency UH β →
      ∀ Φ, IsMethodOutput UG UH Φ ↔ ⇑Φ = ![2, 3, 0, 1]) ∧
    ∀ Φ, IsOptimum G H Φ ↔ ⇑Φ = ![2, 3, 0, 1] := by
  have hG' : ∀ i j, G.adjacency i j = exampleAG i j := fun i j => by
    rw [hG]; fin_cases i <;> fin_cases j <;> simp [exampleAG]
  have hH' : ∀ i j, H.adjacency i j = exampleAH i j := fun i j => by
    rw [hH]; fin_cases i <;> fin_cases j <;> simp [exampleAH]
  simp only [coe_eq_matchingUndirected_iff]
  refine ⟨(certificate_exampleAG hG').1, (certificate_exampleAH hH').1, fun UG α UH β hUG hUH =>
    isMethodOutput_iff_of_close (abs_sub_prodUndirected_le hG' hH' hUG hUH) (by decide +kernel),
    isOptimum_iff_of_int hG' hH' (by decide +kernel)⟩

end Umeyama1988
