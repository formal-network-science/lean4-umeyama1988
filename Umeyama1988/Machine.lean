module

public import AlgorithmAnalysis.RAM.Fragment
public import Umeyama1988.Defs

/-! # The machine

The machine of the statements (`Memory`, `Program`, `Runs`, in [`Defs.lean`](Defs.lean)) is the real
RAM of `AlgorithmAnalysis.RAM` without the constant one, the multiplication and the division of real
numbers. The program of the Hungarian method is written and analyzed on the machine of that library,
which has a program logic for time bounds. `exists_runs` brings a time bound back to the machine of
the statements, for a program that uses no other operations on real numbers than the addition and
the subtraction. -/

@[expose] public section

namespace Umeyama1988

open AlgorithmAnalysis

/-- The memory, as a memory of the library's machine. -/
abbrev Memory.toRAM (s : Memory) : RAM.Memory := ⟨s.nat, s.natArray, s.real, s.realArray⟩

/-- A memory of the library's machine, as a memory of the statements. -/
abbrev Memory.ofRAM (s : RAM.Memory) : Memory := ⟨s.nat, s.natArray, s.real, s.realArray⟩

/-- An expression of the library's machine, as an expression of the statements. -/
def NatExpr.ofRAM : RAM.NatExpr → NatExpr
  | .zero => zero
  | .reg x => reg x
  | .get a i => get a (ofRAM i)
  | .succ e => succ (ofRAM e)
  | .pred e => pred (ofRAM e)

/-- An expression of the library's machine, as an expression of the statements. The value for an
operation that this machine does not have is arbitrary. -/
def RealExpr.ofRAM : RAM.RealExpr → RealExpr
  | .zero => zero
  | .reg x => reg x
  | .get a i => get a (.ofRAM i)
  | .add e e' => add (ofRAM e) (ofRAM e')
  | .sub e e' => sub (ofRAM e) (ofRAM e')
  | .one | .mul _ _ | .div _ _ => zero

/-- A test of the library's machine, as a test of the statements. -/
def Test.ofRAM : RAM.Test → Test
  | .natLt e e' => natLt (.ofRAM e) (.ofRAM e')
  | .natEq e e' => natEq (.ofRAM e) (.ofRAM e')
  | .realLt e e' => realLt (.ofRAM e) (.ofRAM e')

/-- A program of the library's machine, as a program of the statements. -/
def Program.ofRAM : RAM.Program → Program
  | .skip => skip
  | .setNat x e => setNat x (.ofRAM e)
  | .setNatArray a i e => setNatArray a (.ofRAM i) (.ofRAM e)
  | .setReal x e => setReal x (.ofRAM e)
  | .setRealArray a i e => setRealArray a (.ofRAM i) (.ofRAM e)
  | .seq P Q => seq (ofRAM P) (ofRAM Q)
  | .cond b P Q => cond (.ofRAM b) (ofRAM P) (ofRAM Q)
  | .loop b P => loop (.ofRAM b) (ofRAM P)

/-- The operations on real numbers of the machine of the statements. -/
abbrev realOps : RAM.RealOps where
  add := true
  sub := true

theorem NatExpr.eval_ofRAM (s : RAM.Memory) (e : RAM.NatExpr) :
    (ofRAM e).eval (.ofRAM s) = e.eval s := by
  induction e <;> simp_all [ofRAM, eval, RAM.NatExpr.eval]

theorem RealExpr.eval_ofRAM (s : RAM.Memory) {e : RAM.RealExpr} (he : e.usesOnly realOps) :
    (ofRAM e).eval (.ofRAM s) = e.eval s := by
  induction e <;>
    simp_all [ofRAM, eval, RAM.RealExpr.eval, RAM.RealExpr.usesOnly, NatExpr.eval_ofRAM]

theorem Test.holds_ofRAM (s : RAM.Memory) {b : RAM.Test} (hb : b.usesOnly realOps) :
    (ofRAM b).Holds (.ofRAM s) ↔ b.Holds s := by
  cases b <;> simp_all [ofRAM, Holds, RAM.Test.Holds, RAM.Test.usesOnly, NatExpr.eval_ofRAM,
    RealExpr.eval_ofRAM]

/-- A run of the library's machine is a run of the machine of the statements, with the same number
of steps. -/
theorem Runs.ofRAM {P : RAM.Program} {s s' : RAM.Memory} {t : ℕ} (h : RAM.Runs P s t s')
    (hP : P.usesOnly realOps) : Runs (.ofRAM P) (.ofRAM s) t (.ofRAM s') := by
  induction h with
  | skip => exact .skip _
  | setNat s x e =>
    have h := Runs.setNat (.ofRAM s) x (.ofRAM e)
    rwa [NatExpr.eval_ofRAM] at h
  | setNatArray s a i e =>
    have h := Runs.setNatArray (.ofRAM s) a (.ofRAM i) (.ofRAM e)
    rwa [NatExpr.eval_ofRAM, NatExpr.eval_ofRAM] at h
  | setReal s x e =>
    have h := Runs.setReal (.ofRAM s) x (.ofRAM e)
    rwa [RealExpr.eval_ofRAM s hP] at h
  | setRealArray s a i e =>
    have h := Runs.setRealArray (.ofRAM s) a (.ofRAM i) (.ofRAM e)
    rwa [NatExpr.eval_ofRAM, RealExpr.eval_ofRAM s hP] at h
  | seq _ _ ih ih' =>
    simp only [RAM.Program.usesOnly, Bool.and_eq_true] at hP
    exact .seq (ih hP.1) (ih' hP.2)
  | condTrue hb _ ih =>
    simp only [RAM.Program.usesOnly, Bool.and_eq_true] at hP
    exact .condTrue ((Test.holds_ofRAM _ hP.1.1).2 hb) (ih hP.1.2)
  | condFalse hb _ ih =>
    simp only [RAM.Program.usesOnly, Bool.and_eq_true] at hP
    exact .condFalse (mt (Test.holds_ofRAM _ hP.1.1).1 hb) (ih hP.2)
  | loopTrue hb _ _ ih ih' =>
    have hP' := hP
    simp only [RAM.Program.usesOnly, Bool.and_eq_true] at hP'
    exact .loopTrue ((Test.holds_ofRAM _ hP'.1).2 hb) (ih hP'.2) (ih' hP)
  | loopFalse hb =>
    simp only [RAM.Program.usesOnly, Bool.and_eq_true] at hP
    exact .loopFalse (mt (Test.holds_ofRAM _ hP.1).1 hb)

/-- A time bound for a program of the library's machine is one for the machine of the statements. -/
theorem exists_runs {P : RAM.Program} (hP : P.usesOnly realOps) {s : Memory} {T : ℕ}
    {R : RAM.Memory → Prop} (h : RAM.Within P s.toRAM T R) :
    ∃ t s', Runs (.ofRAM P) s t s' ∧ t ≤ T ∧ R s'.toRAM := by
  obtain ⟨t, s', hr, ht, hs'⟩ := h
  exact ⟨t, .ofRAM s', Runs.ofRAM hr hP, ht, hs'⟩

end Umeyama1988
