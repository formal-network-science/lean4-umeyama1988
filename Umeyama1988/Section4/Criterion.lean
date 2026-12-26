module

public import Umeyama1988.Section2

/-! # Section IV-A: directed graphs and the criterion `J'`

Equations (33) to (42): the symmetric and the skew-symmetric components of an adjacency matrix, the
Hermitian matrix `E_G`, and the criterion `J'`, which is `J`. -/

@[expose] public section

namespace Umeyama1988

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : ℕ} {G H : WeightedGraph n} {Φ : Equiv.Perm (Fin n)}

/-- **Equations (33) to (36)** (`eq:33`): a matrix is the sum of a symmetric and of a skew-symmetric
matrix in one way, and these are its components `(A + Aᵀ) / 2` and `(A - Aᵀ) / 2`. -/
theorem equation33 (A S N : Matrix (Fin n) (Fin n) ℝ) :
    (S.IsSymm ∧ Nᵀ = -N ∧ A = S + N) ↔ S = symmetricPart A ∧ N = skewPart A := by
  constructor
  · rintro ⟨hS, hN, rfl⟩
    have hS' : Sᵀ = S := hS
    constructor <;> ext i j <;>
      simp only [symmetricPart, skewPart, transpose_add, hS', hN, Matrix.smul_apply,
        Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul] <;> ring
  · rintro ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · ext i j; simp [symmetricPart]; ring
    · ext i j; simp [skewPart]; ring
    · ext i j; simp [symmetricPart, skewPart]; ring

theorem hermitian_apply (G : WeightedGraph n) (i j : Fin n) : G.hermitian i j =
    ((symmetricPart G.adjacency i j : ℝ) : ℂ) + Complex.I * (skewPart G.adjacency i j : ℝ) := by
  simp [WeightedGraph.hermitian]

/-- **Equations (37) and (38)** (`eq:37`): `E_G` is a Hermitian matrix. -/
theorem isHermitian_hermitian (G : WeightedGraph n) : G.hermitian.IsHermitian := by
  ext i j
  rw [conjTranspose_apply, hermitian_apply, hermitian_apply]
  simp [symmetricPart, skewPart]
  ring

/-- `E_G` is the adjacency matrix when `G` is undirected. -/
theorem hermitian_eq_of_isUndirected (hG : G.IsUndirected) :
    G.hermitian = G.adjacency.map Complex.ofReal := by
  ext i j
  have h := hG i j
  rw [hermitian_apply]
  simp [symmetricPart, skewPart, WeightedGraph.adjacency, h]
  ring

theorem hermitianCriterion_eq_matrixCriterion (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    hermitianCriterion G H Φ = matrixCriterion G.hermitian H.hermitian Φ :=
  norm_conj_permutationMatrix_sub_sq _ _ _

/-- **Equation (42)** (`eq:42`): `J'(P) = ‖P A_GS Pᵀ - A_HS‖² + ‖P A_GN Pᵀ - A_HN‖²`. Minimizing `J'` is
minimizing this sum, and in general no permutation matrix minimizes both terms: `components_counterexample`. -/
theorem equation42 (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    hermitianCriterion G H Φ =
      ‖permutationMatrix ℝ Φ * symmetricPart G.adjacency * (permutationMatrix ℝ Φ)ᵀ -
        symmetricPart H.adjacency‖ ^ 2 +
      ‖permutationMatrix ℝ Φ * skewPart G.adjacency * (permutationMatrix ℝ Φ)ᵀ -
        skewPart H.adjacency‖ ^ 2 := by
  rw [norm_conj_permutationMatrix_sub_sq, norm_conj_permutationMatrix_sub_sq,
    hermitianCriterion_eq_matrixCriterion]
  simp only [matrixCriterion, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hermitian_apply, hermitian_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

/-- **The two criteria** (`sec4:criteria`): the criterion `J'` of Equation (41) is the criterion `J` of
Equation (2), because the symmetric and the skew-symmetric component of a matrix are orthogonal. The
paper says that a permutation matrix that minimizes `J'` "is not, in general, the optimum permutation
matrix which minimizes `J(P)`". That is false: the two criteria are equal for all graphs. -/
theorem hermitianCriterion_eq (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    hermitianCriterion G H Φ = criterion G H Φ := by
  rw [equation42, norm_conj_permutationMatrix_sub_sq, norm_conj_permutationMatrix_sub_sq]
  have h1 : matrixCriterion (symmetricPart G.adjacency) (symmetricPart H.adjacency) Φ +
      matrixCriterion (skewPart G.adjacency) (skewPart H.adjacency) Φ =
      ∑ i, ∑ j, ((G.weight i j - H.weight (Φ i) (Φ j)) ^ 2 / 2 +
        (G.weight j i - H.weight (Φ j) (Φ i)) ^ 2 / 2) := by
    simp only [matrixCriterion, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [symmetricPart, skewPart, WeightedGraph.adjacency]
    ring
  rw [h1]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => (G.weight j i - H.weight (Φ j) (Φ i)) ^ 2 / 2),
    ← Finset.sum_add_distrib, criterion]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => add_halves _

theorem criterion_eq_matrixCriterion_hermitian (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    criterion G H Φ = matrixCriterion G.hermitian H.hermitian Φ := by
  rw [← hermitianCriterion_eq, hermitianCriterion_eq_matrixCriterion]

end Umeyama1988
