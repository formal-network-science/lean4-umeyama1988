module

public import Umeyama1988.Section3.Counterexamples
public import Umeyama1988.Section3.Example
public import Umeyama1988.Section4.Counterexample
public import Umeyama1988.Section4.Example
public import Umeyama1988.Section5
public import Umeyama1988.External.PapadimitriouSteiglitz1982.Basic

/-! # Umeyama 1988: the proofs of the statements of record

Restates each theorem of `Umeyama1988.Challenge` word for word, in the namespace
`Umeyama1988Challenge`, and proves it from the library. It is the entry point of the library. -/


@[expose] public section

namespace Umeyama1988Challenge

open Matrix Umeyama1988
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

/-- **Equation (3)**: `J(Φ) = ‖P A_G Pᵀ - A_H‖²`. -/
theorem criterion_eq (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    criterion G H Φ =
      ‖permutationMatrix ℝ Φ * G.adjacency * (permutationMatrix ℝ Φ)ᵀ - H.adjacency‖ ^ 2 :=
  Umeyama1988.criterion_eq G H Φ

/-- **Theorem 1** (Hoffman and Wielandt): if `A` and `B` are Hermitian matrices with eigenvalues
`α₁ ≥ … ≥ αₙ` and `β₁ ≥ … ≥ βₙ`, counted with multiplicity, then `‖A - B‖² ≥ ∑ᵢ (αᵢ - βᵢ)²`. -/
theorem theorem1 {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {α β : Fin n → ℝ} (hα : Antitone α) (hβ : Antitone β)
    (hAα : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (α i : ℂ)))
    (hBβ : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (β i : ℂ))) :
    ∑ i, (α i - β i) ^ 2 ≤ ‖A - B‖ ^ 2 :=
  Umeyama1988.theorem1 hA hB hα hβ hAα hBβ

/-- **Theorem 2**: for real symmetric matrices `A = U_A Λ_A U_Aᵀ` and `B = U_B Λ_B U_Bᵀ` with distinct
eigenvalues, the minimum of `‖Q A Qᵀ - B‖²` over the orthogonal matrices `Q` is `∑ᵢ (αᵢ - βᵢ)²`, and it
is attained for `Q = U_B S U_Aᵀ`, for every diagonal matrix `S` of signs. -/
theorem theorem2 {A B UA UB : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β) :
    (∀ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      UB * diagonal s * UAᵀ ∈ orthogonalGroup (Fin n) ℝ ∧
      ‖UB * diagonal s * UAᵀ * A * (UB * diagonal s * UAᵀ)ᵀ - B‖ ^ 2 = ∑ i, (α i - β i) ^ 2) ∧
    ∀ Q ∈ orthogonalGroup (Fin n) ℝ, ∑ i, (α i - β i) ^ 2 ≤ ‖Q * A * Qᵀ - B‖ ^ 2 :=
  Umeyama1988.theorem2 hA hB

/-- **Equation (11)**: the orthogonal matrices that minimize `‖Q A Qᵀ - B‖²` are the matrices
`U_B S U_Aᵀ`, where `S` is a diagonal matrix of signs. -/
theorem equation11 {A B UA UB : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) :
    (∀ R ∈ orthogonalGroup (Fin n) ℝ, ‖Q * A * Qᵀ - B‖ ^ 2 ≤ ‖R * A * Rᵀ - B‖ ^ 2) ↔
      ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ Q = UB * diagonal s * UAᵀ :=
  Umeyama1988.equation11 hA hB hQ

/-- **Theorem 3**: the same for Hermitian matrices `C = W_C Γ_C W_C*` and `D = W_D Γ_D W_D*`, over the
unitary matrices `T`, with the matrices `T = W_D S W_C*`, where `S` is a diagonal matrix of complex
numbers of absolute value `1`. -/
theorem theorem3 {C D WC WD : Matrix (Fin n) (Fin n) ℂ} {γ δ : Fin n → ℝ}
    (hC : IsEigendecomposition C WC γ) (hD : IsEigendecomposition D WD δ) :
    (∀ s : Fin n → ℂ, (∀ i, ‖s i‖ = 1) →
      WD * diagonal s * WCᴴ ∈ unitaryGroup (Fin n) ℂ ∧
      ‖WD * diagonal s * WCᴴ * C * (WD * diagonal s * WCᴴ)ᴴ - D‖ ^ 2 = ∑ i, (γ i - δ i) ^ 2) ∧
    ∀ T ∈ unitaryGroup (Fin n) ℂ, ∑ i, (γ i - δ i) ^ 2 ≤ ‖T * C * Tᴴ - D‖ ^ 2 :=
  Umeyama1988.theorem3 hC hD

/-- The unitary matrices that attain the minimum of Theorem 3 are the matrices `W_D S W_C*`. -/
theorem theorem3_minimizers {C D WC WD : Matrix (Fin n) (Fin n) ℂ} {γ δ : Fin n → ℝ}
    (hC : IsEigendecomposition C WC γ) (hD : IsEigendecomposition D WD δ)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T ∈ unitaryGroup (Fin n) ℂ) :
    (∀ R ∈ unitaryGroup (Fin n) ℂ, ‖T * C * Tᴴ - D‖ ^ 2 ≤ ‖R * C * Rᴴ - D‖ ^ 2) ↔
      ∃ s : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ T = WD * diagonal s * WCᴴ :=
  Umeyama1988.theorem3_minimizers hC hD hT

/-- **Equations (15) to (24)**: let `Φ` be an isomorphism between the undirected graphs `G` and `H`.
Its matrix is `P = U_H S U_Gᵀ` for a diagonal matrix `S` of signs, `tr(Pᵀ Ū_H Ū_Gᵀ) = n`, and `P` maximizes
this trace over the permutation matrices. -/
theorem isomorphic {G H : WeightedGraph n} {UG UH : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hG : IsEigendecomposition G.adjacency UG α) (hH : IsEigendecomposition H.adjacency UH β)
    {Φ : Equiv.Perm (Fin n)} (hΦ : criterion G H Φ = 0) :
    (∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      permutationMatrix ℝ Φ = UH * diagonal s * UGᵀ) ∧
    matchingTrace UG UH Φ = n ∧ IsMethodOutput UG UH Φ :=
  Umeyama1988.isomorphic hG hH hΦ

/-- The paper concludes from Equation (24) that, for isomorphic graphs, the optimum permutation matrix
can be obtained as one that maximizes `tr(Pᵀ Ū_H Ū_Gᵀ)`. A matrix that maximizes the trace need not be
optimum, for a graph `G` without node weights whose weights are `0` and `1`, the path on four nodes, and
`H = G`: its adjacency matrix has distinct eigenvalues, and a matching with `J = 8` maximizes the
trace, whichever eigendecompositions are used. -/
theorem path_counterexample : ∃ G : WeightedGraph 4, G.IsUndirected ∧ G.ArcsOnly ∧
    (∀ i j, G.weight i j = 1 ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) ∧
    (∀ i j, G.weight i j = 0 ∨ G.weight i j = 1) ∧
    (∃ U α, IsEigendecomposition G.adjacency U α) ∧
    ∃ Φ : Equiv.Perm (Fin 4), criterion G G Φ = 8 ∧ ¬ IsOptimum G G Φ ∧
      ∀ U α U' α', IsEigendecomposition G.adjacency U α → IsEigendecomposition G.adjacency U' α' →
        IsMethodOutput U U' Φ :=
  Umeyama1988.path_counterexample

/-- When the conclusion holds: for isomorphic graphs, every permutation matrix that maximizes the trace
is an optimum matching if and only if every permutation of the nodes of `G` that preserves the rows of
`Ū_G` is an automorphism of `G`. -/
theorem method_correct {G H : WeightedGraph n} {UG UH : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hG : IsEigendecomposition G.adjacency UG α) (hH : IsEigendecomposition H.adjacency UH β)
    (hiso : Isomorphic G H) :
    (∀ Φ, IsMethodOutput UG UH Φ → IsOptimum G H Φ) ↔
      ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix UG (σ i) k = absMatrix UG i k) →
        ∀ i j, G.weight (σ i) (σ j) = G.weight i j :=
  Umeyama1988.method_correct hG hH hiso

/-- Nearly isomorphic graphs (Section III-A and the abstract), under the same condition: when a
matching `Φ` has a criterion below a bound that depends on `G` only, `Φ` is optimum, and the matchings
that the method can return are the optimum ones. -/
theorem nearly_isomorphic {G : WeightedGraph n} {UG : Matrix (Fin n) (Fin n) ℝ} {α : Fin n → ℝ}
    (hG : IsEigendecomposition G.adjacency UG α)
    (hrows : ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix UG (σ i) k = absMatrix UG i k) →
      ∀ i j, G.weight (σ i) (σ j) = G.weight i j) :
    ∃ ε > 0, ∀ (H : WeightedGraph n) (UH : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → ℝ),
      IsEigendecomposition H.adjacency UH β → ∀ Φ, criterion G H Φ < ε →
        IsOptimum G H Φ ∧ ∀ Ψ, IsMethodOutput UG UH Ψ ↔ IsOptimum G H Ψ :=
  Umeyama1988.nearly_isomorphic hG hrows

/-- **Equation (42)**: `J'(P) = ‖P A_GS Pᵀ - A_HS‖² + ‖P A_GN Pᵀ - A_HN‖²`. -/
theorem equation42 (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    hermitianCriterion G H Φ =
      ‖permutationMatrix ℝ Φ * symmetricPart G.adjacency * (permutationMatrix ℝ Φ)ᵀ -
        symmetricPart H.adjacency‖ ^ 2 +
      ‖permutationMatrix ℝ Φ * skewPart G.adjacency * (permutationMatrix ℝ Φ)ᵀ -
        skewPart H.adjacency‖ ^ 2 :=
  Umeyama1988.equation42 G H Φ

/-- The criterion `J'` of Equation (41) is the criterion `J` of Equation (2). The paper says that a
permutation matrix that minimizes `J'` does not, in general, minimize `J`. -/
theorem hermitianCriterion_eq (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    hermitianCriterion G H Φ = criterion G H Φ :=
  Umeyama1988.hermitianCriterion_eq G H Φ

/-- Equations (15) to (24) for directed graphs (Section IV-A). -/
theorem directed_isomorphic {G H : WeightedGraph n} {WG WH : Matrix (Fin n) (Fin n) ℂ}
    {γ δ : Fin n → ℝ} (hG : IsEigendecomposition G.hermitian WG γ)
    (hH : IsEigendecomposition H.hermitian WH δ) {Φ : Equiv.Perm (Fin n)}
    (hΦ : criterion G H Φ = 0) :
    (∃ s : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ permutationMatrix ℂ Φ = WH * diagonal s * WGᴴ) ∧
    matchingTrace WG WH Φ = n ∧ IsMethodOutput WG WH Φ :=
  Umeyama1988.directed_isomorphic hG hH hΦ

/-- For directed graphs too, a permutation matrix that maximizes the trace need not be an optimum
matching of isomorphic graphs: for the directed cycle on three nodes and `H = G`, every permutation
matrix maximizes it, and one of them has `J = 6`. -/
theorem directedCycle_counterexample : ∃ G : WeightedGraph 3, G.ArcsOnly ∧
    (∀ i j, G.weight i j = if j = i + 1 then 1 else 0) ∧
    (∃ W γ, IsEigendecomposition G.hermitian W γ) ∧
    (∀ W γ W' γ', IsEigendecomposition G.hermitian W γ → IsEigendecomposition G.hermitian W' γ' →
      ∀ Φ, IsMethodOutput W W' Φ) ∧
    ∃ Φ : Equiv.Perm (Fin 3), criterion G G Φ = 6 ∧ ¬ IsOptimum G G Φ :=
  Umeyama1988.directedCycle_counterexample

/-- `method_correct` for directed graphs. -/
theorem directed_method_correct {G H : WeightedGraph n} {WG WH : Matrix (Fin n) (Fin n) ℂ}
    {γ δ : Fin n → ℝ} (hG : IsEigendecomposition G.hermitian WG γ)
    (hH : IsEigendecomposition H.hermitian WH δ) (hiso : Isomorphic G H) :
    (∀ Φ, IsMethodOutput WG WH Φ → IsOptimum G H Φ) ↔
      ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix WG (σ i) k = absMatrix WG i k) →
        ∀ i j, G.weight (σ i) (σ j) = G.weight i j :=
  Umeyama1988.directed_method_correct hG hH hiso

/-- `nearly_isomorphic` for directed graphs. -/
theorem directed_nearly_isomorphic {G : WeightedGraph n} {WG : Matrix (Fin n) (Fin n) ℂ}
    {γ : Fin n → ℝ} (hG : IsEigendecomposition G.hermitian WG γ)
    (hrows : ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix WG (σ i) k = absMatrix WG i k) →
      ∀ i j, G.weight (σ i) (σ j) = G.weight i j) :
    ∃ ε > 0, ∀ (H : WeightedGraph n) (WH : Matrix (Fin n) (Fin n) ℂ) (δ : Fin n → ℝ),
      IsEigendecomposition H.hermitian WH δ → ∀ Φ, criterion G H Φ < ε →
        IsOptimum G H Φ ∧ ∀ Ψ, IsMethodOutput WG WH Ψ ↔ IsOptimum G H Ψ :=
  Umeyama1988.directed_nearly_isomorphic hG hrows

/-- The maximization of `tr(Pᵀ Ū_H Ū_Gᵀ)` over the permutation matrices is the assignment problem for
the matrix `Ū_H Ū_Gᵀ` (Sections III-A and IV-A). The solution `σ = Φ⁻¹` sends the nodes of `H` to those
of `G`, as the permutation `π` of Equation (17). -/
theorem assignment {𝕜 : Type*} [RCLike 𝕜] (UG UH : Matrix (Fin n) (Fin n) 𝕜)
    (Φ : Equiv.Perm (Fin n)) :
    IsMethodOutput UG UH Φ ↔ IsMaximumAssignment (absMatrix UH * (absMatrix UG)ᵀ) Φ.symm :=
  Umeyama1988.assignment UG UH Φ

/-- The assignment problem is solved in time `O(n³)` (Section III-A, from Papadimitriou and
Steiglitz): a program, started on a memory that holds the matrix `x`, halts after at most `C n³` steps
and leaves in the array `p` a permutation `σ` that maximizes `∑ᵢ x(i, σ(i))`. -/
theorem hungarian : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) ℝ) (s : Memory),
    0 < n → s.HoldsMatrix x → ∃ (t : ℕ) (s' : Memory) (σ : Equiv.Perm (Fin n)), Runs P s t s' ∧
      t ≤ C * n ^ 3 ∧ (∀ i : Fin n, s'.natArray "p" i = σ i) ∧ IsMaximumAssignment x σ :=
  External.PapadimitriouSteiglitz1982.hungarian

/-- The example of Section III-B, Equations (25) to (32): both adjacency matrices have distinct
eigenvalues, and the matching that sends the nodes `1, 2, 3, 4` of `G` to the nodes `3, 4, 1, 2` of `H`
is the only one that the method returns and the only optimum one. -/
theorem example_undirected (G H : WeightedGraph 4)
    (hG : G.adjacency = !![0, 5, 8, 6; 5, 0, 5, 1; 8, 5, 0, 2; 6, 1, 2, 0])
    (hH : H.adjacency = !![0, 1, 8, 4; 1, 0, 5, 2; 8, 5, 0, 5; 4, 2, 5, 0]) :
    (∃ UG α, IsEigendecomposition G.adjacency UG α) ∧
    (∃ UH β, IsEigendecomposition H.adjacency UH β) ∧
    (∀ UG α UH β, IsEigendecomposition G.adjacency UG α → IsEigendecomposition H.adjacency UH β →
      ∀ Φ, IsMethodOutput UG UH Φ ↔ ⇑Φ = ![2, 3, 0, 1]) ∧
    ∀ Φ, IsOptimum G H Φ ↔ ⇑Φ = ![2, 3, 0, 1] :=
  Umeyama1988.example_undirected G H hG hH

/-- The example of Section IV-B, Equations (48) to (57): the same for directed graphs, with the
matching that sends the nodes `1, 2, 3, 4` of `G` to the nodes `1, 4, 2, 3` of `H`. -/
theorem example_directed (G H : WeightedGraph 4)
    (hG : G.adjacency = !![0, 3, 4, 2; 0, 0, 1, 2; 1, 0, 0, 1; 0, 0, 1, 0])
    (hH : H.adjacency = !![0, 4, 2, 4; 0, 0, 1, 0; 0, 2, 0, 2; 0, 1, 2, 0]) :
    (∃ WG γ, IsEigendecomposition G.hermitian WG γ) ∧
    (∃ WH δ, IsEigendecomposition H.hermitian WH δ) ∧
    (∀ WG γ WH δ, IsEigendecomposition G.hermitian WG γ → IsEigendecomposition H.hermitian WH δ →
      ∀ Φ, IsMethodOutput WG WH Φ ↔ ⇑Φ = ![0, 3, 1, 2]) ∧
    ∀ Φ, IsOptimum G H Φ ↔ ⇑Φ = ![0, 3, 1, 2] :=
  Umeyama1988.example_directed G H hG hH

end Umeyama1988Challenge

end
