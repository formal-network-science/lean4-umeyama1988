module

public import Umeyama1988.PermutationMatrix
public import Umeyama1988.External.PapadimitriouSteiglitz1982.Basic

/-! # Section III-A: the matching is found by the Hungarian method

The maximization of `tr(Pᵀ Ū_H Ū_Gᵀ)` is an assignment problem (`assignment`), and the program of the
Hungarian method solves it. The same applies to `W̄_H W̄_Gᵀ`, for directed graphs. -/

@[expose] public section

namespace Umeyama1988

open Matrix

/-- **The Hungarian method finds the matching** (`sec3:hungarian`): a program, started on a memory that
holds the matrix `Ū_H Ū_Gᵀ`, halts after at most `C n³` steps and leaves in the array `p` the inverse of a
matching `Φ` whose permutation matrix maximizes `tr(Pᵀ Ū_H Ū_Gᵀ)`: the node `i` of `H` corresponds to the
node `p[i]` of `G`. -/
theorem method_running_time : ∃ (P : Program) (C : ℕ), ∀ {𝕜 : Type} [RCLike 𝕜] (n : ℕ)
    (UG UH : Matrix (Fin n) (Fin n) 𝕜) (s : Memory), 0 < n →
    s.HoldsMatrix (absMatrix UH * (absMatrix UG)ᵀ) →
    ∃ (t : ℕ) (s' : Memory) (Φ : Equiv.Perm (Fin n)), Runs P s t s' ∧ t ≤ C * n ^ 3 ∧
      (∀ i : Fin n, s'.natArray "p" i = Φ.symm i) ∧ IsMethodOutput UG UH Φ := by
  obtain ⟨P, C, h⟩ := External.PapadimitriouSteiglitz1982.hungarian
  refine ⟨P, C, fun n UG UH s hn hs => ?_⟩
  obtain ⟨t, s', σ, hr, ht, hp, hmax⟩ := h n _ s hn hs
  exact ⟨t, s', σ.symm, hr, ht, by simpa using hp, (assignment UG UH _).2 (by simpa using hmax)⟩

end Umeyama1988
