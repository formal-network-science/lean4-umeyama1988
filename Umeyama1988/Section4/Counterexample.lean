module

public import Umeyama1988.Section4.Directed
public import Umeyama1988.Spectral.Orbits

/-! # Section IV: counterexamples

The directed cycle on three nodes, matched with itself, for which the method can return a matching that is
not optimum, and two graphs on three nodes for which no matching minimizes both terms of
Equation (42). -/

@[expose] public section

namespace Umeyama1988

open Matrix
open scoped Matrix.Norms.Frobenius

/-- The directed cycle `0 → 1 → 2 → 0`. -/
def cycleGraph : WeightedGraph 3 where
  weight i j := if j = i + 1 then 1 else 0
  nonneg i j := by split_ifs <;> norm_num

/-- `E_G` for the directed cycle on three nodes. -/
theorem hermitian_cycleGraph : cycleGraph.hermitian =
    !![0, (1 + Complex.I) / 2, (1 - Complex.I) / 2; (1 - Complex.I) / 2, 0, (1 + Complex.I) / 2;
      (1 + Complex.I) / 2, (1 - Complex.I) / 2, 0] := by
  have hw : ∀ i j, cycleGraph.adjacency i j = if j = i + 1 then 1 else 0 := fun _ _ => rfl
  ext i j
  rw [hermitian_apply]
  simp only [symmetricPart, skewPart, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    Matrix.transpose_apply, hw]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- **The method for directed graphs** (`sec4:method-counterexample`): a permutation matrix that
maximizes the trace need not be an optimum matching of isomorphic graphs. For the directed cycle on
three nodes and `H = G`, every permutation matrix maximizes it, and one of them has `J = 6`. -/
theorem directedCycle_counterexample : ∃ G : WeightedGraph 3, G.ArcsOnly ∧
    (∀ i j, G.weight i j = if j = i + 1 then 1 else 0) ∧
    (∃ W γ, IsEigendecomposition G.hermitian W γ) ∧
    (∀ W γ W' γ', IsEigendecomposition G.hermitian W γ → IsEigendecomposition G.hermitian W' γ' →
      ∀ Φ, IsMethodOutput W W' Φ) ∧
    ∃ Φ : Equiv.Perm (Fin 3), criterion G G Φ = 6 ∧ ¬ IsOptimum G G Φ := by
  have hw : ∀ i j, cycleGraph.weight i j = if j = i + 1 then 1 else 0 := fun _ _ => rfl
  have hJ : criterion cycleGraph cycleGraph (Equiv.swap 0 1) = 6 := by
    simp [criterion, hw, Fin.sum_univ_three, Equiv.swap_apply_def]
    norm_num
  refine ⟨cycleGraph, fun i => ?_, hw, ?_, fun W γ W' γ' hW hW' Φ => ?_, Equiv.swap 0 1, hJ,
    fun h => ?_⟩
  · fin_cases i <;> simp [hw]
  · refine exists_isEigendecomposition_of_krylov (v := ![1, 0, 0]) (isHermitian_hermitian _) ?_
    have h1 : krylov cycleGraph.hermitian ![1, 0, 0] =
        !![1, 0, 1; 0, (1 - Complex.I) / 2, Complex.I / 2;
          0, (1 + Complex.I) / 2, -Complex.I / 2] := by
      rw [hermitian_cycleGraph]
      ext i k
      fin_cases k <;> fin_cases i <;>
        simp [krylov, pow_two, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mul_apply] <;>
        ring_nf <;> norm_num [Complex.I_sq]
    rw [h1, det_fin_three]
    simp
    ring_nf
    simp
  · refine isMethodOutput_of_orbit hW hW' fun j => ⟨Equiv.addRight (Φ j - j), ?_, by simp⟩
    rw [← criterion_eq_matrixCriterion_hermitian, criterion_eq_zero_iff]
    intro i k
    simp only [hw, Equiv.coe_addRight]
    congr 1
    apply propext
    rw [add_right_comm]
    exact add_left_inj _
  · have h1 := h 1
    have h2 : criterion cycleGraph cycleGraph 1 = 0 := criterion_eq_zero_iff.2 fun _ _ => rfl
    rw [hJ, h2] at h1
    norm_num at h1

/-- The adjacency matrices of the graph `G` with the arc `2 → 1`, and of the graph `H` with the arcs `1 → 2`,
`2 → 0` and `2 → 1`. -/
def componentsMatrix : Bool → Matrix (Fin 3) (Fin 3) ℤ
  | true => !![0, 0, 0; 0, 0, 0; 0, 1, 0]
  | false => !![0, 0, 0; 0, 0, 1; 1, 1, 0]

theorem componentsMatrix_eq (b : Bool) (i j : Fin 3) :
    componentsMatrix b i j = 0 ∨ componentsMatrix b i j = 1 := by
  cases b <;> fin_cases i <;> fin_cases j <;> decide

/-- The graphs with the adjacency matrices `componentsMatrix`. -/
def componentsGraph (b : Bool) : WeightedGraph 3 where
  weight i j := componentsMatrix b i j
  nonneg i j := by rcases componentsMatrix_eq b i j with h | h <;> simp [h]

/-- **After Equation (42)** (`sec4:components-counterexample`): the paper says that the permutation matrix
that minimizes `J'` "minimizes the differences of the symmetric and the skew-symmetric components of
adjacency matrices at the same time". It minimizes their sum. For two graphs on three nodes, with
weights `0` and `1`, no permutation matrix minimizes both terms of Equation (42). -/
theorem components_counterexample : ∃ G H : WeightedGraph 3, G.ArcsOnly ∧ H.ArcsOnly ∧
    (∀ i j, G.weight i j = 0 ∨ G.weight i j = 1) ∧ (∀ i j, H.weight i j = 0 ∨ H.weight i j = 1) ∧
    ¬ ∃ Φ : Equiv.Perm (Fin 3),
      (∀ Ψ : Equiv.Perm (Fin 3),
        ‖permutationMatrix ℝ Φ * symmetricPart G.adjacency * (permutationMatrix ℝ Φ)ᵀ -
          symmetricPart H.adjacency‖ ^ 2 ≤
        ‖permutationMatrix ℝ Ψ * symmetricPart G.adjacency * (permutationMatrix ℝ Ψ)ᵀ -
          symmetricPart H.adjacency‖ ^ 2) ∧
      ∀ Ψ : Equiv.Perm (Fin 3),
        ‖permutationMatrix ℝ Φ * skewPart G.adjacency * (permutationMatrix ℝ Φ)ᵀ -
          skewPart H.adjacency‖ ^ 2 ≤
        ‖permutationMatrix ℝ Ψ * skewPart G.adjacency * (permutationMatrix ℝ Ψ)ᵀ -
          skewPart H.adjacency‖ ^ 2 := by
  have hw : ∀ b i j, (componentsGraph b).adjacency i j = (componentsMatrix b i j : ℝ) :=
    fun _ _ _ => rfl
  have hloop : ∀ b i, (componentsGraph b).weight i i = 0 := fun b i => by
    cases b <;> fin_cases i <;> simp [componentsGraph, componentsMatrix]
  have h01 : ∀ b i j, (componentsGraph b).weight i j = 0 ∨ (componentsGraph b).weight i j = 1 :=
    fun b i j => by rcases componentsMatrix_eq b i j with h | h <;> simp [componentsGraph, h]
  let p : Equiv.Perm (Fin 3) → ℤ := fun Φ => ∑ i, ∑ j,
    (componentsMatrix true i j + componentsMatrix true j i -
      (componentsMatrix false (Φ i) (Φ j) + componentsMatrix false (Φ j) (Φ i))) ^ 2
  let q : Equiv.Perm (Fin 3) → ℤ := fun Φ => ∑ i, ∑ j,
    (componentsMatrix true i j - componentsMatrix true j i -
      (componentsMatrix false (Φ i) (Φ j) - componentsMatrix false (Φ j) (Φ i))) ^ 2
  have hp : ∀ Φ, matrixCriterion (symmetricPart (componentsGraph true).adjacency)
      (symmetricPart (componentsGraph false).adjacency) Φ = (p Φ : ℝ) / 4 := fun Φ => by
    simp only [p, matrixCriterion, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [symmetricPart, hw]
    ring
  have hq : ∀ Φ, matrixCriterion (skewPart (componentsGraph true).adjacency)
      (skewPart (componentsGraph false).adjacency) Φ = (q Φ : ℝ) / 4 := fun Φ => by
    simp only [q, matrixCriterion, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [skewPart, hw]
    ring
  refine ⟨componentsGraph true, componentsGraph false, hloop true, hloop false, h01 true, h01 false, ?_⟩
  simp only [norm_conj_permutationMatrix_sub_sq, hp, hq,
    div_le_div_iff_of_pos_right (four_pos : (0 : ℝ) < 4), Int.cast_le]
  have key : ¬ ∃ Φ, (∀ Ψ, p Φ ≤ p Ψ) ∧ ∀ Ψ, q Φ ≤ q Ψ := by decide +kernel
  exact key

end Umeyama1988
