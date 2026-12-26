module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Umeyama1988/Challenge.lean`. This module imports exactly what the Challenge imports, which
is only Mathlib. -/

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
