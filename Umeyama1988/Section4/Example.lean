module

public import Umeyama1988.Examples.Basic
public import Umeyama1988.Section4.Criterion

/-! # Section IV-B: the example of directed graphs

Equations (48) to (57). The eigendecompositions are certified by rational approximations to twelve
decimals; the printed tables are rounded to two or three. -/

@[expose] public section

namespace Umeyama1988

open Matrix

/-- Equation (48): the adjacency matrix of `G`. -/
def exampleBG : Matrix (Fin 4) (Fin 4) ℤ := !![0, 3, 4, 2; 0, 0, 1, 2; 1, 0, 0, 1; 0, 0, 1, 0]

/-- Equation (49): the adjacency matrix of `H`. -/
def exampleBH : Matrix (Fin 4) (Fin 4) ℤ := !![0, 4, 2, 4; 0, 0, 1, 0; 0, 2, 0, 2; 0, 1, 2, 0]

/-- The symmetric component of a matrix with integral entries. -/
def symmetricRat (M : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j => ((M i j + M j i : ℤ) : ℚ) / 2

/-- The skew-symmetric component of a matrix with integral entries. -/
def skewRat (M : Matrix (Fin 4) (Fin 4) ℤ) : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j => ((M i j - M j i : ℤ) : ℚ) / 2

theorem hermitian_apply_of_int {G : WeightedGraph 4} {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hG : ∀ i j, G.adjacency i j = M i j) (i j : Fin 4) :
    G.hermitian i j = ⟨symmetricRat M i j, skewRat M i j⟩ := by
  rw [hermitian_apply]
  apply Complex.ext <;>
    simp [symmetricPart, skewPart, symmetricRat, skewRat, hG] <;> ring

/-- **Equation (50)** (`eq:50`): the matrix `E_G`. -/
theorem equation50 {G : WeightedGraph 4} (hG : ∀ i j, G.adjacency i j = exampleBG i j) :
    G.hermitian = (!![0, 1.5, 2.5, 1; 1.5, 0, 0.5, 1; 2.5, 0.5, 0, 1; 1, 1, 1, 0] :
        Matrix (Fin 4) (Fin 4) ℂ) +
      Complex.I • !![0, 1.5, 1.5, 1; -1.5, 0, 0.5, 1; -1.5, -0.5, 0, 0; -1, -1, 0, 0] := by
  ext i j
  rw [hermitian_apply_of_int hG]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [symmetricRat, skewRat, exampleBG] <;> norm_num

/-- **Equation (51)** (`eq:51`): the matrix `E_H`. -/
theorem equation51 {H : WeightedGraph 4} (hH : ∀ i j, H.adjacency i j = exampleBH i j) :
    H.hermitian = (!![0, 2, 1, 2; 2, 0, 1.5, 0.5; 1, 1.5, 0, 2; 2, 0.5, 2, 0] :
        Matrix (Fin 4) (Fin 4) ℂ) +
      Complex.I • !![0, 2, 1, 2; -2, 0, -0.5, -0.5; -1, 0.5, 0, 0; -2, 0.5, 0, 0] := by
  ext i j
  rw [hermitian_apply_of_int hH]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [symmetricRat, skewRat, exampleBH] <;> norm_num

/-- The approximate eigenvalues of `E_G`, times `10¹²`. -/
def nuG : Fin 4 → ℤ := ![4763735920507, 110866389531, -1338744173605, -3535858136433]

/-- The approximate eigenvalues of `E_H`, times `10¹²`. -/
def nuH : Fin 4 → ℤ := ![5689492228458, -352099583319, -1391624683712, -3945767961427]

/-- The real parts of the approximate eigenvectors of `E_G`, times `10¹²`. -/
def reG : Matrix (Fin 4) (Fin 4) ℤ :=
  !![380370186575, 188533395594, 30221963695, 704246391271;
    398698776143, -49382447052, -264193334292, -108598584785;
    498935048828, 170183345976, -230815450745, -457297148257;
    408338582068, -493706774514, 758216743349, -120915645384]

/-- The imaginary parts of the approximate eigenvectors of `E_G`, times `10¹²`. -/
def imG : Matrix (Fin 4) (Fin 4) ℤ :=
  !![484574797734, 247967013228, -117536432504, -113058153130;
    182638361846, -612036795323, -432734993642, 402248063456;
    111855803138, 503220730637, 316300055548, 306457896160;
    0, 0, 0, 0]

/-- The approximate absolute values of the components of the eigenvectors of `E_G`, times `10¹²`. -/
def modG : Matrix (Fin 4) (Fin 4) ℤ :=
  !![616031016617, 311500370631, 121359713477, 713263713929;
    438540175259, 614025785212, 507008572518, 416649921602;
    511319766530, 531218857901, 391562890788, 550488077912;
    408338582068, 493706774514, 758216743349, 120915645384]

/-- The real parts of the approximate eigenvectors of `E_H`, times `10¹²`. -/
def reH : Matrix (Fin 4) (Fin 4) ℤ :=
  !![450765257920, -254279115814, 393920196389, -429982723759;
    449643045563, -699658131197, -188004775406, 489835838120;
    446794016022, 267451619092, -713653209946, -203768790545;
    495124310186, 581906068590, 378976169722, 522124800774]

/-- The imaginary parts of the approximate eigenvectors of `E_H`, times `10¹²`. -/
def imH : Matrix (Fin 4) (Fin 4) ℤ :=
  !![370513209018, 72810602972, 82803772646, -492601931515;
    -112078852447, 54052062366, -80936554400, 104788676366;
    -4138999377, -165688201578, 378351756194, -86036920866;
    0, 0, 0, 0]

/-- The approximate absolute values of the components of the eigenvectors of `E_H`, times `10¹²`. -/
def modH : Matrix (Fin 4) (Fin 4) ℤ :=
  !![583497519964, 264498114633, 402528987637, 653866810340;
    463401054800, 701742920161, 204686397725, 500918970494;
    446813186991, 314615556986, 807744362705, 221187865292;
    495124310186, 581906068590, 378976169722, 522124800774]

variable {G H : WeightedGraph 4} {WG WH : Matrix (Fin 4) (Fin 4) ℂ} {γ δ : Fin 4 → ℝ}

theorem certificate_exampleBG (hG : ∀ i j, G.adjacency i j = exampleBG i j) :
    (∃ U α, IsEigendecomposition G.hermitian U α) ∧ ∀ U α, IsEigendecomposition G.hermitian U α →
      (∀ k, |α k - scaledVec nuG k| ≤ 1 / 10 ^ 8) ∧ ∃ s : Fin 4 → ℂ, (∀ k, ‖s k‖ = 1) ∧
        ∀ j k, ‖U j k * s k - ⟨scaled reG j k, scaled imG j k⟩‖ ≤ 1 / 10 ^ 8 :=
  complex_certificate (hermitian_apply_of_int hG) (isHermitian_hermitian G) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

theorem certificate_exampleBH (hH : ∀ i j, H.adjacency i j = exampleBH i j) :
    (∃ U α, IsEigendecomposition H.hermitian U α) ∧ ∀ U α, IsEigendecomposition H.hermitian U α →
      (∀ k, |α k - scaledVec nuH k| ≤ 1 / 10 ^ 8) ∧ ∃ s : Fin 4 → ℂ, (∀ k, ‖s k‖ = 1) ∧
        ∀ j k, ‖U j k * s k - ⟨scaled reH j k, scaled imH j k⟩‖ ≤ 1 / 10 ^ 8 :=
  complex_certificate (hermitian_apply_of_int hH) (isHermitian_hermitian H) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- From approximate eigenvectors to a rounded table: some eigendecomposition agrees with it. -/
theorem exists_complex_table_of_certificate {A : Matrix (Fin 4) (Fin 4) ℂ} {μ l : Fin 4 → ℚ}
    {X Y S T : Matrix (Fin 4) (Fin 4) ℚ}
    (h : (∃ U α, IsEigendecomposition A U α) ∧ ∀ U α, IsEigendecomposition A U α →
      (∀ k, |α k - μ k| ≤ 1 / 10 ^ 8) ∧ ∃ s : Fin 4 → ℂ, (∀ k, ‖s k‖ = 1) ∧
        ∀ j k, ‖U j k * s k - ⟨X j k, Y j k⟩‖ ≤ 1 / 10 ^ 8)
    (hl : ∀ k, |μ k - l k| ≤ 5 / 10 ^ 3 - 1 / 10 ^ 8)
    (hS : ∀ j k, |X j k - S j k| ≤ 5 / 10 ^ 3 - 1 / 10 ^ 8)
    (hT : ∀ j k, |Y j k - T j k| ≤ 5 / 10 ^ 3 - 1 / 10 ^ 8) :
    ∃ U α, IsEigendecomposition A U α ∧ (∀ k, |α k - l k| ≤ 5 / 10 ^ 3) ∧
      ∀ j k, |(U j k).re - S j k| ≤ 5 / 10 ^ 3 ∧ |(U j k).im - T j k| ≤ 5 / 10 ^ 3 := by
  obtain ⟨⟨U, α, hU⟩, h1⟩ := h
  obtain ⟨h2, s, hs, h3⟩ := h1 U α hU
  refine ⟨_, α, hU.mul_diagonal hs, fun k => ?_, fun j k => ?_⟩
  · have h4 := (Rat.cast_le (K := ℝ)).2 (hl k)
    push_cast at h4
    linarith [abs_sub_le (α k) (μ k : ℝ) (l k), h2 k]
  · have h4 := (Rat.cast_le (K := ℝ)).2 (hS j k)
    have h5 := (Rat.cast_le (K := ℝ)).2 (hT j k)
    push_cast at h4 h5
    rw [Matrix.mul_diagonal]
    have h6 := (Complex.abs_re_le_norm _).trans (h3 j k)
    have h7 := (Complex.abs_im_le_norm _).trans (h3 j k)
    rw [Complex.sub_re] at h6
    rw [Complex.sub_im] at h7
    constructor
    · linarith [abs_sub_le (U j k * s k).re (X j k : ℝ) (S j k)]
    · linarith [abs_sub_le (U j k * s k).im (Y j k : ℝ) (T j k)]

/-- **Equation (52)** (`eq:52`): the eigendecomposition of `E_G`, to the printed decimals. The imaginary
part of the entry `(1, 1)` of `W_G` is printed `0.49`; it is `0.4845…`. -/
theorem equation52 (hG : ∀ i j, G.adjacency i j = exampleBG i j) :
    ∃ W γ, IsEigendecomposition G.hermitian W γ ∧
      (∀ k, |γ k - ((![4.76, 0.11, -1.34, -3.54] k : ℚ) : ℝ)| ≤ 5 / 10 ^ 3) ∧
      ∀ j k, |(W j k).re - ((!![0.38, 0.19, 0.03, 0.70; 0.40, -0.05, -0.26, -0.11;
          0.50, 0.17, -0.23, -0.46; 0.41, -0.49, 0.76, -0.12] j k : ℚ) : ℝ)| ≤ 5 / 10 ^ 3 ∧
        |(W j k).im - ((!![0.48, 0.25, -0.12, -0.11; 0.18, -0.61, -0.43, 0.40;
          0.11, 0.50, 0.32, 0.31; 0, 0, 0, 0] j k : ℚ) : ℝ)| ≤ 5 / 10 ^ 3 :=
  exists_complex_table_of_certificate (certificate_exampleBG hG) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- **Equation (53)** (`eq:53`): the eigendecomposition of `E_H`, to the printed decimals. The imaginary
part of the entry `(2, 4)` of `W_H` is printed `0.11`; it is `0.1047…`. -/
theorem equation53 (hH : ∀ i j, H.adjacency i j = exampleBH i j) :
    ∃ W δ, IsEigendecomposition H.hermitian W δ ∧
      (∀ k, |δ k - ((![5.69, -0.35, -1.39, -3.95] k : ℚ) : ℝ)| ≤ 5 / 10 ^ 3) ∧
      ∀ j k, |(W j k).re - ((!![0.45, -0.25, 0.39, -0.43; 0.45, -0.70, -0.19, 0.49;
          0.45, 0.27, -0.71, -0.20; 0.50, 0.58, 0.38, 0.52] j k : ℚ) : ℝ)| ≤ 5 / 10 ^ 3 ∧
        |(W j k).im - ((!![0.37, 0.07, 0.08, -0.49; -0.11, 0.05, -0.08, 0.10;
          0, -0.17, 0.38, -0.09; 0, 0, 0, 0] j k : ℚ) : ℝ)| ≤ 5 / 10 ^ 3 :=
  exists_complex_table_of_certificate (certificate_exampleBH hH) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The approximation of `W̄`, for all eigendecompositions. -/
theorem abs_norm_sub_le_of_complex_certificate {U : Matrix (Fin 4) (Fin 4) ℂ}
    {X Y Z : Matrix (Fin 4) (Fin 4) ℚ} {s : Fin 4 → ℂ} (hs : ∀ k, ‖s k‖ = 1)
    (h : ∀ j k, ‖U j k * s k - ⟨X j k, Y j k⟩‖ ≤ 1 / 10 ^ 8)
    (hZ : ∀ j k, 1 / 10 ^ 8 ≤ Z j k)
    (hle : ∀ j k, (Z j k - 1 / 10 ^ 8) ^ 2 ≤ X j k ^ 2 + Y j k ^ 2)
    (hge : ∀ j k, X j k ^ 2 + Y j k ^ 2 ≤ (Z j k + 1 / 10 ^ 8) ^ 2) (j k : Fin 4) :
    |‖U j k‖ - Z j k| ≤ 2 / 10 ^ 8 := by
  have h1 := (abs_norm_sub_norm_le (U j k * s k) ⟨X j k, Y j k⟩).trans (h j k)
  rw [norm_mul, hs, mul_one] at h1
  have h2 : |‖(⟨X j k, Y j k⟩ : ℂ)‖ - Z j k| ≤ 1 / 10 ^ 8 := by
    have h3' := (Rat.cast_le (K := ℝ)).2 (hZ j k)
    have h4' := (Rat.cast_le (K := ℝ)).2 (hle j k)
    have h5' := (Rat.cast_le (K := ℝ)).2 (hge j k)
    push_cast at h3' h4' h5'
    have h6 : ‖(⟨X j k, Y j k⟩ : ℂ)‖ ^ 2 = (X j k : ℝ) ^ 2 + (Y j k : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [← h6] at h4' h5'
    have h7 := le_of_sq_le_sq h4' (norm_nonneg _)
    have h8 := le_of_sq_le_sq h5' (by linarith)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (by norm_num))

theorem abs_norm_sub_modG_le (hG : ∀ i j, G.adjacency i j = exampleBG i j)
    (hU : IsEigendecomposition G.hermitian WG γ) (j k : Fin 4) :
    |‖WG j k‖ - scaled modG j k| ≤ 2 / 10 ^ 8 := by
  obtain ⟨-, s, hs, h⟩ := (certificate_exampleBG hG).2 WG γ hU
  exact abs_norm_sub_le_of_complex_certificate hs h
    (fun j k => by fin_cases j <;> fin_cases k <;> decide +kernel) (by decide +kernel)
    (by decide +kernel) j k

theorem abs_norm_sub_modH_le (hH : ∀ i j, H.adjacency i j = exampleBH i j)
    (hU : IsEigendecomposition H.hermitian WH δ) (j k : Fin 4) :
    |‖WH j k‖ - scaled modH j k| ≤ 2 / 10 ^ 8 := by
  obtain ⟨-, s, hs, h⟩ := (certificate_exampleBH hH).2 WH δ hU
  exact abs_norm_sub_le_of_complex_certificate hs h
    (fun j k => by fin_cases j <;> fin_cases k <;> decide +kernel) (by decide +kernel)
    (by decide +kernel) j k

/-- **Equation (54)** (`eq:54`): `W̄_G`, to the printed decimals. -/
theorem equation54 (hG : ∀ i j, G.adjacency i j = exampleBG i j)
    (hU : IsEigendecomposition G.hermitian WG γ) (j k : Fin 4) :
    |absMatrix WG j k - ((!![0.616, 0.312, 0.121, 0.713; 0.439, 0.614, 0.507, 0.417;
      0.511, 0.531, 0.392, 0.550; 0.408, 0.494, 0.758, 0.121] j k : ℚ) : ℝ)| ≤ 5 / 10 ^ 4 := by
  refine abs_sub_table_le (abs_norm_sub_modG_le hG hU j k) ?_
  have h : ∀ j k, |scaled modG j k - (!![0.616, 0.312, 0.121, 0.713; 0.439, 0.614, 0.507, 0.417;
      0.511, 0.531, 0.392, 0.550; 0.408, 0.494, 0.758, 0.121] : Matrix (Fin 4) (Fin 4) ℚ) j k| ≤
      5 / 10 ^ 4 - 2 / 10 ^ 8 := by decide +kernel
  exact ((Rat.cast_le (K := ℝ)).2 (h j k)).trans (by push_cast; rfl)

/-- **Equation (55)** (`eq:55`): `W̄_H`, to the printed decimals. -/
theorem equation55 (hH : ∀ i j, H.adjacency i j = exampleBH i j)
    (hU : IsEigendecomposition H.hermitian WH δ) (j k : Fin 4) :
    |absMatrix WH j k - ((!![0.583, 0.264, 0.403, 0.654; 0.463, 0.702, 0.205, 0.501;
      0.447, 0.315, 0.808, 0.221; 0.495, 0.582, 0.379, 0.522] j k : ℚ) : ℝ)| ≤ 5 / 10 ^ 4 := by
  refine abs_sub_table_le (abs_norm_sub_modH_le hH hU j k) ?_
  have h : ∀ j k, |scaled modH j k - (!![0.583, 0.264, 0.403, 0.654; 0.463, 0.702, 0.205, 0.501;
      0.447, 0.315, 0.808, 0.221; 0.495, 0.582, 0.379, 0.522] : Matrix (Fin 4) (Fin 4) ℚ) j k| ≤
      5 / 10 ^ 4 - 2 / 10 ^ 8 := by decide +kernel
  exact ((Rat.cast_le (K := ℝ)).2 (h j k)).trans (by push_cast; rfl)

/-- The approximation of `W̄_H W̄_Gᵀ`. -/
def prodDirected : Matrix (Fin 4) (Fin 4) ℚ :=
  Matrix.of fun i j => ∑ k, scaled modH i k * scaled modG j k

theorem abs_sub_prodDirected_le (hG : ∀ i j, G.adjacency i j = exampleBG i j)
    (hH : ∀ i j, H.adjacency i j = exampleBH i j) (hWG : IsEigendecomposition G.hermitian WG γ)
    (hWH : IsEigendecomposition H.hermitian WH δ) (i j : Fin 4) :
    |(absMatrix WH * (absMatrix WG)ᵀ) i j - prodDirected i j| ≤ 2 / 10 ^ 7 :=
  abs_mul_transpose_sub_le hWG.unitary hWH.unitary (abs_norm_sub_modG_le hG hWG)
    (abs_norm_sub_modH_le hH hWH) i j

/-- **Equation (56)** (`eq:56`): `W̄_H W̄_Gᵀ`, to the printed decimals. -/
theorem equation56 (hG : ∀ i j, G.adjacency i j = exampleBG i j)
    (hH : ∀ i j, H.adjacency i j = exampleBH i j) (hWG : IsEigendecomposition G.hermitian WG γ)
    (hWH : IsEigendecomposition H.hermitian WH δ) (i j : Fin 4) :
    |(absMatrix WH * (absMatrix WG)ᵀ) i j -
      ((!![0.957, 0.895, 0.956, 0.753; 0.886, 0.947, 0.966, 0.751;
        0.629, 0.891, 0.834, 0.977; 0.905, 0.984, 0.998, 0.840] i j : ℚ) : ℝ)| ≤ 5 / 10 ^ 4 := by
  refine abs_sub_table_le (abs_sub_prodDirected_le hG hH hWG hWH i j) ?_
  have h : ∀ i j, |prodDirected i j - (!![0.957, 0.895, 0.956, 0.753; 0.886, 0.947, 0.966, 0.751;
      0.629, 0.891, 0.834, 0.977; 0.905, 0.984, 0.998, 0.840] : Matrix (Fin 4) (Fin 4) ℚ) i j| ≤
      5 / 10 ^ 4 - 2 / 10 ^ 7 := by decide +kernel
  exact ((Rat.cast_le (K := ℝ)).2 (h i j)).trans (by push_cast; rfl)

/-- **Equation (57)** (`eq:57`): the permutation matrix that the paper prints is that of the matching
`matchingDirected`. -/
theorem equation57 : permutationMatrix ℝ matchingDirected =
    !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [permutationMatrix, matchingDirected]

/-- **The example of Section IV-B** (`ex:directed`): both Hermitian matrices have distinct eigenvalues,
and the matching that sends the nodes `1, 2, 3, 4` of `G` to the nodes `1, 4, 2, 3` of `H` is the only one
that the method returns and the only optimum one. -/
theorem example_directed (G H : WeightedGraph 4)
    (hG : G.adjacency = !![0, 3, 4, 2; 0, 0, 1, 2; 1, 0, 0, 1; 0, 0, 1, 0])
    (hH : H.adjacency = !![0, 4, 2, 4; 0, 0, 1, 0; 0, 2, 0, 2; 0, 1, 2, 0]) :
    (∃ WG γ, IsEigendecomposition G.hermitian WG γ) ∧
    (∃ WH δ, IsEigendecomposition H.hermitian WH δ) ∧
    (∀ WG γ WH δ, IsEigendecomposition G.hermitian WG γ → IsEigendecomposition H.hermitian WH δ →
      ∀ Φ, IsMethodOutput WG WH Φ ↔ ⇑Φ = ![0, 3, 1, 2]) ∧
    ∀ Φ, IsOptimum G H Φ ↔ ⇑Φ = ![0, 3, 1, 2] := by
  have hG' : ∀ i j, G.adjacency i j = exampleBG i j := fun i j => by
    rw [hG]; fin_cases i <;> fin_cases j <;> simp [exampleBG]
  have hH' : ∀ i j, H.adjacency i j = exampleBH i j := fun i j => by
    rw [hH]; fin_cases i <;> fin_cases j <;> simp [exampleBH]
  simp only [coe_eq_matchingDirected_iff]
  refine ⟨(certificate_exampleBG hG').1, (certificate_exampleBH hH').1, fun WG γ WH δ hWG hWH =>
    isMethodOutput_iff_of_close (abs_sub_prodDirected_le hG' hH' hWG hWH) (by decide +kernel),
    isOptimum_iff_of_int hG' hH' (by decide +kernel)⟩

end Umeyama1988
