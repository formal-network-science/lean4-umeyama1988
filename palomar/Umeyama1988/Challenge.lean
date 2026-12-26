module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Umeyama 1988: the statements of record

S. Umeyama, *An eigendecomposition approach to weighted graph matching problems*, IEEE Transactions on
Pattern Analysis and Machine Intelligence 10 (1988), 695-703, <https://doi.org/10.1109/34.6778>.

Two weighted graphs `G` and `H` have `n` nodes each. The weighted graph matching problem asks for the
one-to-one correspondence `Φ` between their nodes that minimizes the sum `J(Φ)` of the squares of the
differences between corresponding weights. The paper replaces the permutation matrices by the
orthogonal ones, for which the problem is solved by the eigendecompositions of the adjacency
matrices, and derives a method: the correspondence whose permutation matrix `P` maximizes
`tr(Pᵀ Ū_H Ū_Gᵀ)`, where `Ū` has the absolute values of the entries of the matrix `U` of eigenvectors.
For directed graphs it uses the Hermitian matrices `E = (A + Aᵀ)/2 + i (A - Aᵀ)/2` instead.

* `criterion_eq` is Equation (3): `J(Φ) = ‖P A_G Pᵀ - A_H‖²`, with the Euclidean (Frobenius) norm.
* `theorem1` is the theorem of Hoffman and Wielandt for Hermitian matrices, which the paper cites.
* `theorem2` and `theorem3` give the minimum over the orthogonal and over the unitary matrices, and
  `equation11` and `theorem3_minimizers` say which matrices attain it.
* `isomorphic` and `directed_isomorphic`: when `G` and `H` are isomorphic, the matrix `P` of an
  isomorphism is `U_H S U_Gᵀ` (`W_H S W_G*`) for a diagonal matrix `S` of numbers of absolute value `1`,
  and `P` maximizes the trace, with the value `n`.
* The paper: "Therefore, when `G` and `H` are isomorphic, the optimum permutation matrix can be obtained
  as a permutation matrix `P` which maximizes `tr(Pᵀ Ū_H Ū_Gᵀ)`." The optimum is one of the matrices that
  maximize the trace, but another of them, which the method can return, need not be optimum:
  `path_counterexample` (the path on four nodes, matched with itself) and
  `directedCycle_counterexample` (the directed cycle on three nodes).
* `method_correct` and `directed_method_correct` say exactly when every matrix that maximizes the trace
  is optimum: when every permutation of the nodes of `G` that preserves the rows of `Ū_G` is an
  automorphism of `G`. `nearly_isomorphic` and `directed_nearly_isomorphic` make precise, under the same
  condition, the paper's claim about graphs that are sufficiently close to each other.
* `equation42` and `hermitianCriterion_eq`: the paper's criterion `J'` for directed graphs is the sum
  of those of the symmetric and of the skew-symmetric components, and it is `J`. The paper says that
  the two have different minimizers in general.
* `assignment` and `hungarian`: the maximization of the trace is an instance of the assignment
  problem, which a program of a random-access machine with unit costs solves in time `O(n³)`.
* `example_undirected` and `example_directed` are the paper's two examples: the method returns the
  matching that the paper prints, and it is the only optimum one.

The nodes are numbered from `0`. The eigendecompositions are given, as in the paper, with distinct
eigenvalues in decreasing order (`IsEigendecomposition`). -/

-- BEGIN SHARED DEFINITIONS
@[expose] public section

namespace Umeyama1988

open Matrix
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

/-! ### Weighted graphs and their matching (Section II) -/

/-- A weighted graph on the nodes `0, …, n - 1`. The number `weight i j` is the weight of the arc from
`i` to `j`, for `i ≠ j`, and `weight i i` that of the node `i`: it is `0` for the graphs of the paper,
which have weights on their arcs only, and the paper remarks that the method extends to weights on
the nodes. -/
structure WeightedGraph (n : ℕ) where
  weight : Fin n → Fin n → ℝ
  nonneg : ∀ i j, 0 ≤ weight i j

namespace WeightedGraph

/-- Only the arcs have weights: `a_ii = 0` in Equation (1). -/
def ArcsOnly (G : WeightedGraph n) : Prop := ∀ i, G.weight i i = 0

/-- The graph is undirected: its weighting function is symmetric. -/
def IsUndirected (G : WeightedGraph n) : Prop := ∀ i j, G.weight i j = G.weight j i

/-- Equation (1): the adjacency matrix. -/
def adjacency (G : WeightedGraph n) : Matrix (Fin n) (Fin n) ℝ := Matrix.of G.weight

end WeightedGraph

/-- Equation (2): the criterion `J(Φ) = ∑ᵢ ∑ⱼ (w₁(vᵢ, vⱼ) - w₂(Φ(vᵢ), Φ(vⱼ)))²` of a one-to-one
correspondence `Φ` between the nodes of `G` and those of `H`. -/
def criterion (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, ∑ j, (G.weight i j - H.weight (Φ i) (Φ j)) ^ 2

/-- `Φ` is an optimum matching: it minimizes the criterion. -/
def IsOptimum (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) : Prop :=
  ∀ Ψ, criterion G H Φ ≤ criterion G H Ψ

/-- `G` and `H` are isomorphic: a correspondence makes the criterion equal to `0`. -/
def Isomorphic (G H : WeightedGraph n) : Prop := ∃ Φ, criterion G H Φ = 0

/-- The permutation matrix `P` that represents `Φ`: its entry `(i, j)` is `1` when the node `j` of `G`
corresponds to the node `i` of `H`, and `0` otherwise. -/
def permutationMatrix (𝕜 : Type*) [Zero 𝕜] [One 𝕜] (Φ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j => if i = Φ j then 1 else 0

/-! ### Eigendecompositions and the method (Sections III and IV) -/

section Method

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `A = U diag(α₁, …, αₙ) U*` with `U` unitary and `α₁ > … > αₙ`. For `𝕜 = ℝ` the matrix `U` is
orthogonal and `U*` is its transpose. -/
structure IsEigendecomposition (A U : Matrix (Fin n) (Fin n) 𝕜) (α : Fin n → ℝ) : Prop where
  unitary : U ∈ unitaryGroup (Fin n) 𝕜
  strictAnti : StrictAnti α
  eq : A = U * diagonal (fun i => (α i : 𝕜)) * Uᴴ

/-- `Ū`: the matrix of the absolute values of the entries of `U`. -/
def absMatrix (U : Matrix (Fin n) (Fin n) 𝕜) : Matrix (Fin n) (Fin n) ℝ := U.map fun z => ‖z‖

/-- `tr(Pᵀ Ū_H Ū_Gᵀ)`, for the permutation matrix `P` of `Φ`. -/
def matchingTrace (UG UH : Matrix (Fin n) (Fin n) 𝕜) (Φ : Equiv.Perm (Fin n)) : ℝ :=
  trace ((permutationMatrix ℝ Φ)ᵀ * (absMatrix UH * (absMatrix UG)ᵀ))

/-- The method can return `Φ`: its permutation matrix maximizes `tr(Pᵀ Ū_H Ū_Gᵀ)`. -/
def IsMethodOutput (UG UH : Matrix (Fin n) (Fin n) 𝕜) (Φ : Equiv.Perm (Fin n)) : Prop :=
  ∀ Ψ, matchingTrace UG UH Ψ ≤ matchingTrace UG UH Φ

end Method

/-- The symmetric component `(A + Aᵀ) / 2`, as in Equations (33) and (35). -/
noncomputable def symmetricPart (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- The skew-symmetric component `(A - Aᵀ) / 2`, as in Equations (34) and (36). -/
noncomputable def skewPart (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (A - Aᵀ)

/-- Equations (37) and (38): `E_G = A_GS + i A_GN`. -/
noncomputable def WeightedGraph.hermitian (G : WeightedGraph n) : Matrix (Fin n) (Fin n) ℂ :=
  (symmetricPart G.adjacency).map Complex.ofReal +
    Complex.I • (skewPart G.adjacency).map Complex.ofReal

/-- Equation (41): the criterion `J'(P) = ‖P E_G Pᵀ - E_H‖²` for directed graphs. -/
noncomputable def hermitianCriterion (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) : ℝ :=
  ‖permutationMatrix ℂ Φ * G.hermitian * (permutationMatrix ℂ Φ)ᵀ - H.hermitian‖ ^ 2

/-! ### The machine

The running time of the Hungarian method is that of a program on a random-access machine with unit
costs. Its memory has registers and arrays of natural numbers, which can be addresses, and registers
and arrays of real numbers. A program can copy, compare, and address indirectly. On natural numbers
it can only add or subtract one, so that the numbers it computes exceed those of the input by at most
a constant times the number of steps. On real numbers it can only add and subtract, at unit cost
whatever their size. -/

/-- The memory of the machine. Registers and arrays have names. -/
@[ext]
structure Memory where
  nat : String → ℕ
  natArray : String → ℕ → ℕ
  real : String → ℝ
  realArray : String → ℕ → ℝ

/-- The expressions whose values are natural numbers. -/
inductive NatExpr
  | zero
  | reg (x : String)
  | get (a : String) (i : NatExpr)
  | succ (e : NatExpr)
  | pred (e : NatExpr)

/-- The value of an expression. -/
def NatExpr.eval (s : Memory) : NatExpr → ℕ
  | zero => 0
  | reg x => s.nat x
  | get a i => s.natArray a (i.eval s)
  | succ e => e.eval s + 1
  | pred e => e.eval s - 1

/-- The expressions whose values are real numbers. -/
inductive RealExpr
  | zero
  | reg (x : String)
  | get (a : String) (i : NatExpr)
  | add (e e' : RealExpr)
  | sub (e e' : RealExpr)

/-- The value of an expression. -/
noncomputable def RealExpr.eval (s : Memory) : RealExpr → ℝ
  | zero => 0
  | reg x => s.real x
  | get a i => s.realArray a (i.eval s)
  | add e e' => e.eval s + e'.eval s
  | sub e e' => e.eval s - e'.eval s

/-- The tests: comparisons of two numbers. -/
inductive Test
  | natLt (e e' : NatExpr)
  | natEq (e e' : NatExpr)
  | realLt (e e' : RealExpr)

/-- The test succeeds. -/
def Test.Holds (s : Memory) : Test → Prop
  | natLt e e' => e.eval s < e'.eval s
  | natEq e e' => e.eval s = e'.eval s
  | realLt e e' => e.eval s < e'.eval s

/-- The programs. -/
inductive Program
  | skip
  | setNat (x : String) (e : NatExpr)
  | setNatArray (a : String) (i e : NatExpr)
  | setReal (x : String) (e : RealExpr)
  | setRealArray (a : String) (i : NatExpr) (e : RealExpr)
  | seq (P Q : Program)
  | cond (b : Test) (P Q : Program)
  | loop (b : Test) (P : Program)

/-- `Runs P s t s'`: started on the memory `s`, the program `P` halts after `t` steps with the
memory `s'`. Each assignment and each test takes one step. (A program is a fixed finite text, so
that counting the operations inside its expressions would change `t` by a constant factor only.) -/
inductive Runs : Program → Memory → ℕ → Memory → Prop
  | skip (s) : Runs .skip s 1 s
  | setNat (s x e) : Runs (.setNat x e) s 1 { s with nat := Function.update s.nat x (e.eval s) }
  | setNatArray (s a i e) : Runs (.setNatArray a i e) s 1
      { s with
        natArray := Function.update s.natArray a
          (Function.update (s.natArray a) (i.eval s) (e.eval s)) }
  | setReal (s x e) : Runs (.setReal x e) s 1
      { s with real := Function.update s.real x (e.eval s) }
  | setRealArray (s a i e) : Runs (.setRealArray a i e) s 1
      { s with
        realArray := Function.update s.realArray a
          (Function.update (s.realArray a) (i.eval s) (e.eval s)) }
  | seq {P Q s s' s'' t t'} (first : Runs P s t s') (second : Runs Q s' t' s'') :
      Runs (.seq P Q) s (t + t') s''
  | condTrue {b P Q s s' t} (test : b.Holds s) (branch : Runs P s t s') :
      Runs (.cond b P Q) s (t + 1) s'
  | condFalse {b P Q s s' t} (test : ¬ b.Holds s) (branch : Runs Q s t s') :
      Runs (.cond b P Q) s (t + 1) s'
  | loopTrue {b P s s' s'' t t'} (test : b.Holds s) (body : Runs P s t s')
      (rest : Runs (.loop b P) s' t' s'') : Runs (.loop b P) s (t + t' + 1) s''
  | loopFalse {b P s} (test : ¬ b.Holds s) : Runs (.loop b P) s 1 s

/-- The memory holds the matrix `x`: the register `n` is its size, and the array `x` has its rows one
after the other. -/
structure Memory.HoldsMatrix (s : Memory) (x : Matrix (Fin n) (Fin n) ℝ) : Prop where
  size : s.nat "n" = n
  entry : ∀ i j : Fin n, s.realArray "x" (n * i + j) = x i j

/-- `σ` solves the assignment problem for `x`: it maximizes `∑ᵢ x(i, σ(i))`. -/
def IsMaximumAssignment (x : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ τ : Equiv.Perm (Fin n), ∑ i, x i (τ i) ≤ ∑ i, x i (σ i)

end Umeyama1988

end

-- END SHARED DEFINITIONS

@[expose] public section

namespace Umeyama1988Challenge

open Matrix Umeyama1988
open scoped Matrix.Norms.Frobenius

variable {n : ℕ}

/-- **Equation (3)**: `J(Φ) = ‖P A_G Pᵀ - A_H‖²`. -/
theorem criterion_eq (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    criterion G H Φ =
      ‖permutationMatrix ℝ Φ * G.adjacency * (permutationMatrix ℝ Φ)ᵀ - H.adjacency‖ ^ 2 := by
  sorry

/-- **Theorem 1** (Hoffman and Wielandt): if `A` and `B` are Hermitian matrices with eigenvalues
`α₁ ≥ … ≥ αₙ` and `β₁ ≥ … ≥ βₙ`, counted with multiplicity, then `‖A - B‖² ≥ ∑ᵢ (αᵢ - βᵢ)²`. -/
theorem theorem1 {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {α β : Fin n → ℝ} (hα : Antitone α) (hβ : Antitone β)
    (hAα : A.charpoly = ∏ i, (Polynomial.X - Polynomial.C (α i : ℂ)))
    (hBβ : B.charpoly = ∏ i, (Polynomial.X - Polynomial.C (β i : ℂ))) :
    ∑ i, (α i - β i) ^ 2 ≤ ‖A - B‖ ^ 2 := by
  sorry

/-- **Theorem 2**: for real symmetric matrices `A = U_A Λ_A U_Aᵀ` and `B = U_B Λ_B U_Bᵀ` with distinct
eigenvalues, the minimum of `‖Q A Qᵀ - B‖²` over the orthogonal matrices `Q` is `∑ᵢ (αᵢ - βᵢ)²`, and it
is attained for `Q = U_B S U_Aᵀ`, for every diagonal matrix `S` of signs. -/
theorem theorem2 {A B UA UB : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β) :
    (∀ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) →
      UB * diagonal s * UAᵀ ∈ orthogonalGroup (Fin n) ℝ ∧
      ‖UB * diagonal s * UAᵀ * A * (UB * diagonal s * UAᵀ)ᵀ - B‖ ^ 2 = ∑ i, (α i - β i) ^ 2) ∧
    ∀ Q ∈ orthogonalGroup (Fin n) ℝ, ∑ i, (α i - β i) ^ 2 ≤ ‖Q * A * Qᵀ - B‖ ^ 2 := by
  sorry

/-- **Equation (11)**: the orthogonal matrices that minimize `‖Q A Qᵀ - B‖²` are the matrices
`U_B S U_Aᵀ`, where `S` is a diagonal matrix of signs. -/
theorem equation11 {A B UA UB : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hA : IsEigendecomposition A UA α) (hB : IsEigendecomposition B UB β)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ orthogonalGroup (Fin n) ℝ) :
    (∀ R ∈ orthogonalGroup (Fin n) ℝ, ‖Q * A * Qᵀ - B‖ ^ 2 ≤ ‖R * A * Rᵀ - B‖ ^ 2) ↔
      ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ Q = UB * diagonal s * UAᵀ := by
  sorry

/-- **Theorem 3**: the same for Hermitian matrices `C = W_C Γ_C W_C*` and `D = W_D Γ_D W_D*`, over the
unitary matrices `T`, with the matrices `T = W_D S W_C*`, where `S` is a diagonal matrix of complex
numbers of absolute value `1`. -/
theorem theorem3 {C D WC WD : Matrix (Fin n) (Fin n) ℂ} {γ δ : Fin n → ℝ}
    (hC : IsEigendecomposition C WC γ) (hD : IsEigendecomposition D WD δ) :
    (∀ s : Fin n → ℂ, (∀ i, ‖s i‖ = 1) →
      WD * diagonal s * WCᴴ ∈ unitaryGroup (Fin n) ℂ ∧
      ‖WD * diagonal s * WCᴴ * C * (WD * diagonal s * WCᴴ)ᴴ - D‖ ^ 2 = ∑ i, (γ i - δ i) ^ 2) ∧
    ∀ T ∈ unitaryGroup (Fin n) ℂ, ∑ i, (γ i - δ i) ^ 2 ≤ ‖T * C * Tᴴ - D‖ ^ 2 := by
  sorry

/-- The unitary matrices that attain the minimum of Theorem 3 are the matrices `W_D S W_C*`. The paper
says that these attain it, and not that they are the only ones. -/
theorem theorem3_minimizers {C D WC WD : Matrix (Fin n) (Fin n) ℂ} {γ δ : Fin n → ℝ}
    (hC : IsEigendecomposition C WC γ) (hD : IsEigendecomposition D WD δ)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T ∈ unitaryGroup (Fin n) ℂ) :
    (∀ R ∈ unitaryGroup (Fin n) ℂ, ‖T * C * Tᴴ - D‖ ^ 2 ≤ ‖R * C * Rᴴ - D‖ ^ 2) ↔
      ∃ s : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ T = WD * diagonal s * WCᴴ := by
  sorry

/-- **Equations (15) to (24)**: let `Φ` be an isomorphism between the undirected graphs `G` and `H`.
Its matrix is `P = U_H S U_Gᵀ` for a diagonal matrix `S` of signs, `tr(Pᵀ Ū_H Ū_Gᵀ) = n`, and `P` maximizes
this trace over the permutation matrices. -/
theorem isomorphic {G H : WeightedGraph n} {UG UH : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hG : IsEigendecomposition G.adjacency UG α) (hH : IsEigendecomposition H.adjacency UH β)
    {Φ : Equiv.Perm (Fin n)} (hΦ : criterion G H Φ = 0) :
    (∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      permutationMatrix ℝ Φ = UH * diagonal s * UGᵀ) ∧
    matchingTrace UG UH Φ = n ∧ IsMethodOutput UG UH Φ := by
  sorry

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
        IsMethodOutput U U' Φ := by
  sorry

/-- When the conclusion holds: for isomorphic graphs, every permutation matrix that maximizes the trace
is an optimum matching if and only if every permutation of the nodes of `G` that preserves the rows of
`Ū_G` is an automorphism of `G`. -/
theorem method_correct {G H : WeightedGraph n} {UG UH : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hG : IsEigendecomposition G.adjacency UG α) (hH : IsEigendecomposition H.adjacency UH β)
    (hiso : Isomorphic G H) :
    (∀ Φ, IsMethodOutput UG UH Φ → IsOptimum G H Φ) ↔
      ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix UG (σ i) k = absMatrix UG i k) →
        ∀ i j, G.weight (σ i) (σ j) = G.weight i j := by
  sorry

/-- Nearly isomorphic graphs (Section III-A and the abstract), under the same condition: when a
matching `Φ` has a criterion below a bound that depends on `G` only, `Φ` is optimum, and the matchings
that the method can return are the optimum ones. -/
theorem nearly_isomorphic {G : WeightedGraph n} {UG : Matrix (Fin n) (Fin n) ℝ} {α : Fin n → ℝ}
    (hG : IsEigendecomposition G.adjacency UG α)
    (hrows : ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix UG (σ i) k = absMatrix UG i k) →
      ∀ i j, G.weight (σ i) (σ j) = G.weight i j) :
    ∃ ε > 0, ∀ (H : WeightedGraph n) (UH : Matrix (Fin n) (Fin n) ℝ) (β : Fin n → ℝ),
      IsEigendecomposition H.adjacency UH β → ∀ Φ, criterion G H Φ < ε →
        IsOptimum G H Φ ∧ ∀ Ψ, IsMethodOutput UG UH Ψ ↔ IsOptimum G H Ψ := by
  sorry

/-- **Equation (42)**: `J'(P) = ‖P A_GS Pᵀ - A_HS‖² + ‖P A_GN Pᵀ - A_HN‖²`. -/
theorem equation42 (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    hermitianCriterion G H Φ =
      ‖permutationMatrix ℝ Φ * symmetricPart G.adjacency * (permutationMatrix ℝ Φ)ᵀ -
        symmetricPart H.adjacency‖ ^ 2 +
      ‖permutationMatrix ℝ Φ * skewPart G.adjacency * (permutationMatrix ℝ Φ)ᵀ -
        skewPart H.adjacency‖ ^ 2 := by
  sorry

/-- The criterion `J'` of Equation (41) is the criterion `J` of Equation (2), for all graphs. The paper
says that a permutation matrix that minimizes `J'` does not, in general, minimize `J`, which is
false. -/
theorem hermitianCriterion_eq (G H : WeightedGraph n) (Φ : Equiv.Perm (Fin n)) :
    hermitianCriterion G H Φ = criterion G H Φ := by
  sorry

/-- Equations (15) to (24) for directed graphs (Section IV-A). -/
theorem directed_isomorphic {G H : WeightedGraph n} {WG WH : Matrix (Fin n) (Fin n) ℂ}
    {γ δ : Fin n → ℝ} (hG : IsEigendecomposition G.hermitian WG γ)
    (hH : IsEigendecomposition H.hermitian WH δ) {Φ : Equiv.Perm (Fin n)}
    (hΦ : criterion G H Φ = 0) :
    (∃ s : Fin n → ℂ, (∀ i, ‖s i‖ = 1) ∧ permutationMatrix ℂ Φ = WH * diagonal s * WGᴴ) ∧
    matchingTrace WG WH Φ = n ∧ IsMethodOutput WG WH Φ := by
  sorry

/-- For directed graphs too, a permutation matrix that maximizes the trace need not be an optimum
matching of isomorphic graphs: for the directed cycle on three nodes and `H = G`, every permutation
matrix maximizes it, and one of them has `J = 6`. -/
theorem directedCycle_counterexample : ∃ G : WeightedGraph 3, G.ArcsOnly ∧
    (∀ i j, G.weight i j = if j = i + 1 then 1 else 0) ∧
    (∃ W γ, IsEigendecomposition G.hermitian W γ) ∧
    (∀ W γ W' γ', IsEigendecomposition G.hermitian W γ → IsEigendecomposition G.hermitian W' γ' →
      ∀ Φ, IsMethodOutput W W' Φ) ∧
    ∃ Φ : Equiv.Perm (Fin 3), criterion G G Φ = 6 ∧ ¬ IsOptimum G G Φ := by
  sorry

/-- `method_correct` for directed graphs. -/
theorem directed_method_correct {G H : WeightedGraph n} {WG WH : Matrix (Fin n) (Fin n) ℂ}
    {γ δ : Fin n → ℝ} (hG : IsEigendecomposition G.hermitian WG γ)
    (hH : IsEigendecomposition H.hermitian WH δ) (hiso : Isomorphic G H) :
    (∀ Φ, IsMethodOutput WG WH Φ → IsOptimum G H Φ) ↔
      ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix WG (σ i) k = absMatrix WG i k) →
        ∀ i j, G.weight (σ i) (σ j) = G.weight i j := by
  sorry

/-- `nearly_isomorphic` for directed graphs. -/
theorem directed_nearly_isomorphic {G : WeightedGraph n} {WG : Matrix (Fin n) (Fin n) ℂ}
    {γ : Fin n → ℝ} (hG : IsEigendecomposition G.hermitian WG γ)
    (hrows : ∀ σ : Equiv.Perm (Fin n), (∀ i k, absMatrix WG (σ i) k = absMatrix WG i k) →
      ∀ i j, G.weight (σ i) (σ j) = G.weight i j) :
    ∃ ε > 0, ∀ (H : WeightedGraph n) (WH : Matrix (Fin n) (Fin n) ℂ) (δ : Fin n → ℝ),
      IsEigendecomposition H.hermitian WH δ → ∀ Φ, criterion G H Φ < ε →
        IsOptimum G H Φ ∧ ∀ Ψ, IsMethodOutput WG WH Ψ ↔ IsOptimum G H Ψ := by
  sorry

/-- The maximization of `tr(Pᵀ Ū_H Ū_Gᵀ)` over the permutation matrices is the assignment problem for
the matrix `Ū_H Ū_Gᵀ` (Sections III-A and IV-A). The solution `σ = Φ⁻¹` sends the nodes of `H` to those
of `G`, as the permutation `π` of Equation (17). -/
theorem assignment {𝕜 : Type*} [RCLike 𝕜] (UG UH : Matrix (Fin n) (Fin n) 𝕜)
    (Φ : Equiv.Perm (Fin n)) :
    IsMethodOutput UG UH Φ ↔ IsMaximumAssignment (absMatrix UH * (absMatrix UG)ᵀ) Φ.symm := by
  sorry

/-- The assignment problem is solved in time `O(n³)` (Section III-A, from Papadimitriou and
Steiglitz): a program, started on a memory that holds the matrix `x`, halts after at most `C n³` steps
and leaves in the array `p` a permutation `σ` that maximizes `∑ᵢ x(i, σ(i))`. -/
theorem hungarian : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) ℝ) (s : Memory),
    0 < n → s.HoldsMatrix x → ∃ (t : ℕ) (s' : Memory) (σ : Equiv.Perm (Fin n)), Runs P s t s' ∧
      t ≤ C * n ^ 3 ∧ (∀ i : Fin n, s'.natArray "p" i = σ i) ∧ IsMaximumAssignment x σ := by
  sorry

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
    ∀ Φ, IsOptimum G H Φ ↔ ⇑Φ = ![2, 3, 0, 1] := by
  sorry

/-- The example of Section IV-B, Equations (48) to (57): the same for directed graphs, with the
matching that sends the nodes `1, 2, 3, 4` of `G` to the nodes `1, 4, 2, 3` of `H`. -/
theorem example_directed (G H : WeightedGraph 4)
    (hG : G.adjacency = !![0, 3, 4, 2; 0, 0, 1, 2; 1, 0, 0, 1; 0, 0, 1, 0])
    (hH : H.adjacency = !![0, 4, 2, 4; 0, 0, 1, 0; 0, 2, 0, 2; 0, 1, 2, 0]) :
    (∃ WG γ, IsEigendecomposition G.hermitian WG γ) ∧
    (∃ WH δ, IsEigendecomposition H.hermitian WH δ) ∧
    (∀ WG γ WH δ, IsEigendecomposition G.hermitian WG γ → IsEigendecomposition H.hermitian WH δ →
      ∀ Φ, IsMethodOutput WG WH Φ ↔ ⇑Φ = ![0, 3, 1, 2]) ∧
    ∀ Φ, IsOptimum G H Φ ↔ ⇑Φ = ![0, 3, 1, 2] := by
  sorry

end Umeyama1988Challenge

end
