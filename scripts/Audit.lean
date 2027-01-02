module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Umeyama1988/`
-- (`External/` and the paper's library), the paper's Solution in `palomar/`, and the modules of the
-- libraries this repository requires (of Algorithm Analysis, those of the real RAM that the proofs
-- use), but no Challenge, which holds a copy of the paper's definitions under the library's names.
-- Generate the lines of this repository with
--   { find Umeyama1988 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
import all AlgorithmAnalysis.RAM.Compose
import all AlgorithmAnalysis.RAM.Fragment
import all AlgorithmAnalysis.RAM.Logic
import all AlgorithmAnalysis.RAM.Loops
import all AlgorithmAnalysis.RAM.Model
import all AlgorithmAnalysis.RAM.Notation
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.EdgeIndicators
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Order.LargestSubset
import all NetworkScience.ForMathlib.Probability.Bernstein
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.MarkovPath
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic
import all NetSciAlignment
import all Umeyama1988.Basic.Matrix.DoublyStochastic
import all Umeyama1988.Basic.Matrix.Unitary
import all Umeyama1988.Defs
import all Umeyama1988.Examples.Basic
import all Umeyama1988.External.HoffmanWielandt1953.Hermitian
import all Umeyama1988.External.PapadimitriouSteiglitz1982.Basic
import all Umeyama1988.External.PapadimitriouSteiglitz1982.Loops
import all Umeyama1988.External.PapadimitriouSteiglitz1982.Potentials
import all Umeyama1988.External.PapadimitriouSteiglitz1982.Program
import all Umeyama1988.External.PapadimitriouSteiglitz1982.Search
import all Umeyama1988.Machine
import all Umeyama1988.PermutationMatrix
import all Umeyama1988.Section2
import all Umeyama1988.Section3.Counterexamples
import all Umeyama1988.Section3.Example
import all Umeyama1988.Section3.Hungarian
import all Umeyama1988.Section3.Undirected
import all Umeyama1988.Section4.Counterexample
import all Umeyama1988.Section4.Criterion
import all Umeyama1988.Section4.Directed
import all Umeyama1988.Section4.Example
import all Umeyama1988.Section5
import all Umeyama1988.Spectral.Certificate
import all Umeyama1988.Spectral.Distinct
import all Umeyama1988.Spectral.Isomorphic
import all Umeyama1988.Spectral.Minimum
import all Umeyama1988.Spectral.Near
import all Umeyama1988.Spectral.Orbits
import all Umeyama1988.Spectral.Perturbation
import all Umeyama1988.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `route_check.py` compares these routes with the results that
the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, with a short label: the theorems proved in `External/`.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("hoffman wielandt", ``External.HoffmanWielandt1953.sum_sub_sq_le),
   ("hungarian method", ``External.PapadimitriouSteiglitz1982.hungarian)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("eq:1", ``Umeyama1988.equation1),
   ("eq:3", ``Umeyama1988.criterion_eq),
   ("eq:4", ``Umeyama1988.equation4),
   ("sec2:graph-isomorphism", ``Umeyama1988.isomorphic_ofSimpleGraph_iff),
   ("sec2:node-weights", ``Umeyama1988.criterion_eq_arcs_add_nodes),
   ("sec3:orthogonal", ``Umeyama1988.permutationMatrix_mem_unitaryGroup),
   ("sec3:multiple-roots", ``Umeyama1988.multiple_eigenvalues),
   ("sec3:small-perturbations", ``Umeyama1988.small_perturbations),
   ("sec3:small-perturbations-counterexample", ``Umeyama1988.perturbation_counterexample),
   ("cited:hoffman-wielandt", ``External.HoffmanWielandt1953.sum_sub_sq_le),
   ("thm:1", ``Umeyama1988.theorem1),
   ("eq:9", ``Umeyama1988.IsEigendecomposition.le_norm_conj_sub_sq),
   ("eq:10", ``Umeyama1988.IsEigendecomposition.norm_minimizer_conj_sub_sq),
   ("thm:2", ``Umeyama1988.theorem2),
   ("eq:11", ``Umeyama1988.equation11),
   ("eq:15", ``Umeyama1988.IsEigendecomposition.equation15),
   ("eq:16", ``Umeyama1988.IsEigendecomposition.equation16),
   ("eq:18", ``Umeyama1988.equation18),
   ("eq:20", ``Umeyama1988.equation20),
   ("eq:21", ``Umeyama1988.equation21),
   ("eq:22", ``Umeyama1988.equation22),
   ("eq:23", ``Umeyama1988.equation23),
   ("eq:24", ``Umeyama1988.equation24),
   ("sec3:maximizes", ``Umeyama1988.isMethodOutput_of_eq_zero),
   ("sec3:isomorphic", ``Umeyama1988.isomorphic),
   ("sec3:method-counterexample", ``Umeyama1988.path_counterexample),
   ("sec3:method", ``Umeyama1988.method_correct),
   ("sec3:assignment", ``Umeyama1988.assignment),
   ("cited:hungarian", ``External.PapadimitriouSteiglitz1982.hungarian),
   ("sec3:hungarian", ``Umeyama1988.method_running_time),
   ("sec3:nearly", ``Umeyama1988.nearly_isomorphic),
   ("eq:27", ``Umeyama1988.equation27),
   ("eq:28", ``Umeyama1988.equation28),
   ("eq:29", ``Umeyama1988.equation29),
   ("eq:30", ``Umeyama1988.equation30),
   ("eq:31", ``Umeyama1988.equation31),
   ("eq:32", ``Umeyama1988.equation32),
   ("ex:undirected", ``Umeyama1988.example_undirected),
   ("eq:33", ``Umeyama1988.equation33),
   ("eq:37", ``Umeyama1988.isHermitian_hermitian),
   ("eq:42", ``Umeyama1988.equation42),
   ("sec4:criteria", ``Umeyama1988.hermitianCriterion_eq),
   ("sec4:components-counterexample", ``Umeyama1988.components_counterexample),
   ("thm:3", ``Umeyama1988.theorem3),
   ("thm:3-minimizers", ``Umeyama1988.theorem3_minimizers),
   ("sec4:multiple-roots", ``Umeyama1988.directed_multiple_eigenvalues),
   ("sec4:isomorphic", ``Umeyama1988.directed_isomorphic),
   ("sec4:method-counterexample", ``Umeyama1988.directedCycle_counterexample),
   ("sec4:method", ``Umeyama1988.directed_method_correct),
   ("sec4:nearly", ``Umeyama1988.directed_nearly_isomorphic),
   ("eq:50", ``Umeyama1988.equation50),
   ("eq:51", ``Umeyama1988.equation51),
   ("eq:52", ``Umeyama1988.equation52),
   ("eq:53", ``Umeyama1988.equation53),
   ("eq:54", ``Umeyama1988.equation54),
   ("eq:55", ``Umeyama1988.equation55),
   ("eq:56", ``Umeyama1988.equation56),
   ("eq:57", ``Umeyama1988.equation57),
   ("ex:directed", ``Umeyama1988.example_directed),
   ("eq:58", ``Umeyama1988.equation58),
   ("sec5:hill-climbing", ``Umeyama1988.hill_climbing)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Umeyama1988/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Umeyama1988Challenge.criterion_eq,
   ``Umeyama1988Challenge.theorem1,
   ``Umeyama1988Challenge.theorem2,
   ``Umeyama1988Challenge.equation11,
   ``Umeyama1988Challenge.theorem3,
   ``Umeyama1988Challenge.theorem3_minimizers,
   ``Umeyama1988Challenge.isomorphic,
   ``Umeyama1988Challenge.path_counterexample,
   ``Umeyama1988Challenge.method_correct,
   ``Umeyama1988Challenge.nearly_isomorphic,
   ``Umeyama1988Challenge.equation42,
   ``Umeyama1988Challenge.hermitianCriterion_eq,
   ``Umeyama1988Challenge.directed_isomorphic,
   ``Umeyama1988Challenge.directedCycle_counterexample,
   ``Umeyama1988Challenge.directed_method_correct,
   ``Umeyama1988Challenge.directed_nearly_isomorphic,
   ``Umeyama1988Challenge.assignment,
   ``Umeyama1988Challenge.hungarian,
   ``Umeyama1988Challenge.example_undirected,
   ``Umeyama1988Challenge.example_directed]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Umeyama1988` (`External/`, the
paper's library and the Solution), but not the Challenge, or of a library that this repository
requires beyond Mathlib. -/
meta def isLibraryModule (m : Name) : Bool :=
  m != `Umeyama1988.Challenge &&
    [`Umeyama1988, `AlgorithmAnalysis, `NetworkScience, `NetSciAlignment].any (·.isPrefixOf m)

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
