module

public import Umeyama1988.External.PapadimitriouSteiglitz1982.Search
public import Umeyama1988.Machine

/-! # The Hungarian method solves the assignment problem in cubic time

C. H. Papadimitriou, K. Steiglitz, *Combinatorial Optimization: Algorithms and Complexity*,
Prentice-Hall, 1982, in the form in which the paper cites it. -/

@[expose] public section

namespace External.PapadimitriouSteiglitz1982

open Umeyama1988
open AlgorithmAnalysis.RAM (Within wp_seq)

variable {n : ℕ} {s : Memory}

/-- The program halts within `78 n ^ 3` steps, and the array `p` gives a largest assignment. -/
theorem program_within {x : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n) (hs : s.HoldsMatrix x) :
    Within program s.toRAM (78 * n ^ 3) fun s' => ∃ σ : Equiv.Perm (Fin n),
      (∀ i : Fin n, s'.natArray "p" i = σ i) ∧ IsMaximumAssignment x σ := by
  have h1 : n ≤ n * n := Nat.le_mul_self n
  have h2 : n * n ≤ n * n * n := Nat.le_mul_of_pos_right _ hn
  have h3 : (5 * n + 4 + 2) * n = 5 * (n * n) + 6 * n := by ring
  have h4 : (18 * n * n + 23 * n + 8 + 2) * n = 18 * (n * n * n) + 23 * (n * n) + 10 * n := by ring
  have h5 : n ^ 3 = n * n * n := by ring
  apply Within.of_wp
  rw [program, wp_seq]
  refine (prepare_spec (s := s.toRAM) hs.size rfl).wp (by omega) ?_
  rintro s₁ k₁ ⟨hB, hf, hc⟩ - hk₁
  rw [wp_seq]
  refine (Within.forLt (N := n) (c := 18 * n * n + 23 * n + 8)
    (fun i => HoldsRows n (s.realArray "x") i) (by decide) hB.size ?_ ?_).wp (by omega) ?_
  · exact ⟨⟨by simp [hB.size], by simp [hB.matrix], by simpa using hB.offset⟩, by simpa using hf,
      by simpa using Matching.empty hc⟩
  · intro i s' hi hi' hn' hR
    refine (insertRow_holds hR hi' hi).frame.mono le_rfl ?_
    rintro s'' ⟨⟨hB', hf', hM'⟩, hF⟩
    exact ⟨(hF.nat _ (by decide)).trans hi', hB'.size,
      ⟨by simp [hB'.size], by simp [hB'.matrix], by simpa using hB'.offset⟩, by simpa using hf',
      by simpa using hM'⟩
  · rintro s₂ k₂ ⟨⟨hB, hf, hM⟩, -, -⟩ - hk₂
    refine (invert_spec hB.size fun j hj k hk =>
      hM.inj j hj.le k hk.le hj.ne hk.ne (hM.lt_of_full hj)).wp (by omega) ?_
    rintro s₃ k₃ hp - -
    obtain ⟨σ, hσ, hmax⟩ := hM.isMaximum hf hp
    refine ⟨σ, hσ, fun τ => ?_⟩
    simpa only [entry, hs.entry] using hmax τ

/-- **The Hungarian method** (`cited:hungarian`) solves the assignment problem in `O(n³)` steps: on a
memory that holds a real matrix `x`, the program halts within `C n ^ 3` steps, and the array `p`
then holds a permutation `σ` that makes the sum of the entries `x i (σ i)` largest. The argument is
primal-dual, with potentials on the rows and the columns and the least slack of each column. -/
theorem hungarian : ∃ (P : Program) (C : ℕ), ∀ (n : ℕ) (x : Matrix (Fin n) (Fin n) ℝ) (s : Memory),
    0 < n → s.HoldsMatrix x → ∃ (t : ℕ) (s' : Memory) (σ : Equiv.Perm (Fin n)),
      Runs P s t s' ∧ t ≤ C * n ^ 3 ∧ (∀ i : Fin n, s'.natArray "p" i = σ i) ∧
      IsMaximumAssignment x σ :=
  ⟨.ofRAM program, 78, fun _ _ _ hn hs =>
    let ⟨t, s', hr, ht, σ, hσ, hmax⟩ := exists_runs (by decide) (program_within hn hs)
    ⟨t, s', σ, hr, ht, hσ, hmax⟩⟩

end External.PapadimitriouSteiglitz1982
