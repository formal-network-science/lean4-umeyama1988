module

public import Umeyama1988.Section4.Directed
public import Umeyama1988.Spectral.Orbits

/-! # Section IV: where the method fails

The directed cycle on three nodes, matched with itself. -/

@[expose] public section

namespace Umeyama1988

open Matrix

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
        ring_nf <;> simp [Complex.I_sq] <;> ring
    rw [h1, det_fin_three]
    simp
    ring_nf
    simp [Complex.I_sq]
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

end Umeyama1988
