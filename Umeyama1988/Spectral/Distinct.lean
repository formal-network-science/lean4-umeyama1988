module

public import Umeyama1988.Spectral.Isomorphic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Data.Fin.Tuple.Sort

/-! # Matrices with distinct eigenvalues

A Hermitian matrix `A` with a cyclic vector `v`, that is, such that `v, A v, …, Aⁿ⁻¹ v` are linearly
independent, has distinct eigenvalues, and so an eigendecomposition as the paper assumes. The path on
`n` nodes, which `path_counterexample` and the perturbations of Sections III-A and IV-A use, is an
example: its first node is a cyclic vector of its adjacency matrix, and of every matrix close to a large
multiple of it. -/

@[expose] public section

namespace Umeyama1988

open Matrix Polynomial

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] {A U : Matrix (Fin n) (Fin n) 𝕜} {α : Fin n → ℝ}
  {v : Fin n → 𝕜}

/-- The matrix with the columns `v, A v, …, Aⁿ⁻¹ v`. -/
def krylov {R : Type*} [CommRing R] (A : Matrix (Fin n) (Fin n) R) (v : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (A ^ (k : ℕ) *ᵥ v) i

/-- Numbers in a list without repetitions can be put in decreasing order. -/
theorem exists_strictAnti_comp {α : Fin n → ℝ} (hα : Function.Injective α) :
    ∃ σ : Equiv.Perm (Fin n), StrictAnti (α ∘ σ) := by
  refine ⟨Tuple.sort fun i => -α i, ?_⟩
  have h : Monotone ((fun i => -α i) ∘ Tuple.sort fun i => -α i) := Tuple.monotone_sort _
  refine Antitone.strictAnti_of_injective (fun i j hij => ?_) (hα.comp (Equiv.injective _))
  exact neg_le_neg_iff.1 (h hij)

/-- A Hermitian matrix whose eigenvalues are distinct has an eigendecomposition with the eigenvalues in
decreasing order. -/
theorem exists_isEigendecomposition_of_injective (hA : A.IsHermitian)
    (hinj : Function.Injective hA.eigenvalues) :
    ∃ (U : Matrix (Fin n) (Fin n) 𝕜) (α : Fin n → ℝ), IsEigendecomposition A U α := by
  obtain ⟨σ, hσ⟩ := exists_strictAnti_comp hinj
  obtain ⟨U, hU, hAU⟩ := hA.exists_unitary_diagonalization (α := hA.eigenvalues ∘ σ) (by
    rw [hA.charpoly_eq]
    exact (Equiv.prod_comp σ fun i => X - C (hA.eigenvalues i : 𝕜)).symm)
  exact ⟨U, _, hU, hσ, hAU⟩

/-- A Hermitian matrix with a cyclic vector has an eigendecomposition with distinct eigenvalues. -/
theorem exists_isEigendecomposition_of_krylov (hA : A.IsHermitian) (h : (krylov A v).det ≠ 0) :
    ∃ (U : Matrix (Fin n) (Fin n) 𝕜) (α : Fin n → ℝ), IsEigendecomposition A U α := by
  obtain ⟨V, hV, hAV⟩ := hA.exists_unitary_diagonalization hA.charpoly_eq
  set μ := hA.eigenvalues
  have hV' : Vᴴ * V = 1 := mem_unitaryGroup_iff'.1 hV
  have hpow : ∀ k : ℕ, Vᴴ * A ^ k = diagonal (fun i => (μ i : 𝕜) ^ k) * Vᴴ := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Vᴴ * A = diagonal (fun i => (μ i : 𝕜)) * Vᴴ := by
        conv_lhs => rw [hAV]
        rw [Matrix.mul_assoc V, ← Matrix.mul_assoc, hV', Matrix.one_mul]
      rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, ← Matrix.mul_assoc,
        diagonal_mul_diagonal]
      simp [pow_succ]
  have hK : Vᴴ * krylov A v = diagonal (Vᴴ *ᵥ v) * vandermonde fun i => (μ i : 𝕜) := by
    ext i k
    have h1 : (Vᴴ * krylov A v) i k = (Vᴴ *ᵥ (A ^ (k : ℕ) *ᵥ v)) i := rfl
    rw [h1, mulVec_mulVec, hpow, ← mulVec_mulVec, mulVec_diagonal, Matrix.diagonal_mul,
      vandermonde_apply, mul_comm]
  have hdet : (vandermonde fun i => (μ i : 𝕜)).det ≠ 0 := fun h0 => by
    have h1 := congrArg det hK
    rw [det_mul, det_mul, h0, mul_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · have h2 := congrArg det hV'
      rw [det_mul, h1, zero_mul, det_one] at h2
      exact zero_ne_one h2
    · exact h h1
  have hinj : Function.Injective μ := fun i j hij =>
    det_vandermonde_ne_zero_iff.1 hdet (by simp [hij])
  exact exists_isEigendecomposition_of_injective hA hinj

/-- A positive multiple of a matrix with distinct eigenvalues has distinct eigenvalues. -/
theorem IsEigendecomposition.smul (h : IsEigendecomposition A U α) {t : ℝ} (ht : 0 < t) :
    IsEigendecomposition ((t : 𝕜) • A) U fun i => t * α i where
  unitary := h.unitary
  strictAnti := fun _ _ hij => mul_lt_mul_of_pos_left (h.strictAnti hij) ht
  eq := by
    have hd : (diagonal fun i => ((t * α i : ℝ) : 𝕜)) = (t : 𝕜) • diagonal fun i => (α i : 𝕜) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    conv_lhs => rw [h.eq]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul]

/-- The adjacency matrix of the path `0, 1, …, n - 1`. -/
def pathMatrix (R : Type*) [Zero R] [One R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0

section Path

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The vector of the first node. -/
def firstNode (R : Type*) [Zero R] [One R] (n : ℕ) : Fin n → R := fun i => if (i : ℕ) = 0 then 1 else 0

/-- In `k` steps from its first node, a path reaches the node `k`, in one way, and no later node. -/
theorem pathMatrix_pow_mulVec_firstNode (k : ℕ) :
    ∀ i : Fin n, (k < i → (pathMatrix R n ^ k *ᵥ firstNode R n) i = 0) ∧
      ((i : ℕ) = k → (pathMatrix R n ^ k *ᵥ firstNode R n) i = 1) := by
  induction k with
  | zero =>
    intro i
    simp only [pow_zero, one_mulVec, firstNode]
    exact ⟨fun h => by simp [Nat.pos_iff_ne_zero.1 h], fun h => by simp [h]⟩
  | succ k ih =>
    intro i
    rw [pow_succ', ← mulVec_mulVec]
    set w := pathMatrix R n ^ k *ᵥ firstNode R n
    have hsum : (pathMatrix R n *ᵥ w) i = ∑ j, pathMatrix R n i j * w j := rfl
    rw [hsum]
    constructor
    · intro hi
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : k < j
      · rw [(ih j).1 hj, mul_zero]
      · have : ¬ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by omega
        simp [pathMatrix, this]
    · intro hi
      have hk : k < n := by omega
      refine (Finset.sum_eq_single (⟨k, hk⟩ : Fin n) (fun j _ hj => ?_) (by simp)).trans ?_
      · by_cases hj' : k < j
        · rw [(ih j).1 hj', mul_zero]
        · have h1 : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
          have : ¬ ((i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) := by omega
          simp [pathMatrix, this]
      · rw [(ih ⟨k, hk⟩).2 rfl, mul_one]
        have : (k : ℕ) + 1 = i := hi.symm
        simp [pathMatrix, this]

theorem det_krylov_pathMatrix : (krylov (pathMatrix R n) (firstNode R n)).det = 1 := by
  rw [det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    exact (pathMatrix_pow_mulVec_firstNode (i : ℕ) i).2 rfl
  · intro i j hij
    exact (pathMatrix_pow_mulVec_firstNode (j : ℕ) i).1 hij

end Path

theorem isHermitian_pathMatrix : (pathMatrix 𝕜 n).IsHermitian := by
  ext i j
  by_cases h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
  · simp [pathMatrix, h, or_comm.1 h]
  · have h1 := not_or.1 h
    simp [pathMatrix, h1]

/-- The path has distinct eigenvalues. -/
theorem exists_isEigendecomposition_pathMatrix :
    ∃ (U : Matrix (Fin n) (Fin n) 𝕜) (α : Fin n → ℝ),
      IsEigendecomposition (pathMatrix 𝕜 n) U α :=
  exists_isEigendecomposition_of_krylov (v := firstNode 𝕜 n) isHermitian_pathMatrix
    (by rw [det_krylov_pathMatrix]; exact one_ne_zero)

/-- The perturbation that `multiple_eigenvalues` uses: the matrix `A + t B`, where `B` is the adjacency
matrix of a path, has distinct eigenvalues for every sufficiently small `t > 0`. -/
theorem exists_isEigendecomposition_add_pathMatrix (hA : A.IsHermitian) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → ∃ (U : Matrix (Fin n) (Fin n) 𝕜) (α : Fin n → ℝ),
      IsEigendecomposition (A + (t : 𝕜) • pathMatrix 𝕜 n) U α := by
  -- the determinant of the vectors `(B + x A)ᵏ e`, a polynomial in `x`
  set M : Matrix (Fin n) (Fin n) 𝕜[X] := pathMatrix 𝕜[X] n + (X : 𝕜[X]) • A.map C with hM
  set q : 𝕜[X] := (krylov M (firstNode 𝕜[X] n)).det with hq
  have heval : ∀ x : 𝕜, q.eval x =
      (krylov (pathMatrix 𝕜 n + x • A) (firstNode 𝕜 n)).det := fun x => by
    have h1 : M.map (evalRingHom x) = pathMatrix 𝕜 n + x • A := by
      ext i j
      by_cases h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i <;>
        simp [hM, pathMatrix, h, mul_comm x]
    have h2 : (evalRingHom x) ∘ firstNode 𝕜[X] n = firstNode 𝕜 n := by
      funext i
      by_cases h : (i : ℕ) = 0 <;> simp [firstNode, h]
    have h3 : (krylov M (firstNode 𝕜[X] n)).map (evalRingHom x) =
        krylov (pathMatrix 𝕜 n + x • A) (firstNode 𝕜 n) := by
      ext i k
      have := RingHom.map_mulVec (evalRingHom x) (M ^ (k : ℕ)) (firstNode 𝕜[X] n) i
      simp only [krylov, Matrix.map_apply, Matrix.of_apply]
      rw [this, h2, Matrix.map_pow, h1]
    rw [← h3, ← coe_evalRingHom, hq, RingHom.map_det]
    rfl
  have hq0 : q ≠ 0 := fun h => by
    have := heval 0
    rw [h, zero_smul, add_zero, det_krylov_pathMatrix, eval_zero] at this
    exact zero_ne_one this
  -- the inverses of the positive real roots are finitely many
  have hfin : (q.roots.toFinset : Set 𝕜).Finite := Finset.finite_toSet _
  have hfin' : {t : ℝ | 0 < t ∧ q.eval ((t⁻¹ : ℝ) : 𝕜) = 0}.Finite := by
    refine (hfin.preimage (f := fun t : ℝ => ((t⁻¹ : ℝ) : 𝕜)) ?_).subset ?_
    · exact fun a _ b _ hab => inv_injective (RCLike.ofReal_injective hab)
    · intro t ht
      simpa [hq0] using ht.2
  obtain ⟨ε, hε, hεt⟩ : ∃ ε > 0, ∀ t ∈ {t : ℝ | 0 < t ∧ q.eval ((t⁻¹ : ℝ) : 𝕜) = 0}, ε ≤ t := by
    rcases Set.eq_empty_or_nonempty {t : ℝ | 0 < t ∧ q.eval ((t⁻¹ : ℝ) : 𝕜) = 0} with h | h
    · exact ⟨1, one_pos, fun t ht => absurd (h ▸ ht) (Set.notMem_empty t)⟩
    · obtain ⟨t, ht, hmin⟩ := hfin'.exists_minimal h
      exact ⟨t, ht.1, fun u hu => (le_total t u).elim id fun h' => hmin hu h'⟩
  refine ⟨ε, hε, fun t ht htε => ?_⟩
  have hne : q.eval ((t⁻¹ : ℝ) : 𝕜) ≠ 0 := fun h => absurd (hεt t ⟨ht, h⟩) (not_le.2 htε)
  rw [heval] at hne
  have hherm : (pathMatrix 𝕜 n + ((t⁻¹ : ℝ) : 𝕜) • A).IsHermitian := by
    refine isHermitian_pathMatrix.add ?_
    rw [IsHermitian, conjTranspose_smul, hA.eq]
    simp
  obtain ⟨U, α, hU⟩ := exists_isEigendecomposition_of_krylov hherm hne
  have h1 := hU.smul ht
  have h2 : (t : 𝕜) • (pathMatrix 𝕜 n + ((t⁻¹ : ℝ) : 𝕜) • A) = A + (t : 𝕜) • pathMatrix 𝕜 n := by
    rw [smul_add, smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ ht.ne', RCLike.ofReal_one,
      one_smul, add_comm]
  rw [h2] at h1
  exact ⟨U, _, h1⟩

end Umeyama1988
