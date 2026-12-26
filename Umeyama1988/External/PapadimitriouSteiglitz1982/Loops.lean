module

public import AlgorithmAnalysis.RAM.Compose
public import AlgorithmAnalysis.RAM.Loops
public import Umeyama1988.External.PapadimitriouSteiglitz1982.Program
public import Mathlib.Tactic.Push

/-! # The Hungarian method: the loops over the columns

What each loop of the program does to the arrays, and in how many steps. -/

@[expose] public section

namespace External.PapadimitriouSteiglitz1982

open AlgorithmAnalysis.RAM Function

variable {n : ℕ} {s : Memory}

/-- The entry `(i, j)` of the matrix that the array `x` holds. -/
def entry (n : ℕ) (x : ℕ → ℝ) (i j : ℕ) : ℝ := x (n * i + j)

/-- What the program keeps from the end of `prepare` on: the size, the matrix, and the indices of
the first entries of its rows. -/
structure Base (n : ℕ) (x : ℕ → ℝ) (s : Memory) : Prop where
  size : s.nat "n" = n
  matrix : s.realArray "x" = x
  offset : ∀ i < n, s.natArray "r" i = n * i

/-- A program that writes none of these keeps them. -/
theorem Base.frame {x : ℕ → ℝ} {P : Program} {s s' : Memory} (h : Base n x s) (hf : Frame P s s')
    (h1 : "n" ∉ P.natWrites) (h2 : "x" ∉ P.realArrayWrites) (h3 : "r" ∉ P.natArrayWrites) :
    Base n x s' where
  size := (hf.nat _ h1).trans h.size
  matrix := (hf.realArray _ h2).trans h.matrix
  offset i hi := by rw [hf.natArray _ h3]; exact h.offset i hi

theorem forall_lt_succ {p : ℕ → Prop} {j : ℕ} (h : ∀ k < j, p k) (h' : p j) :
    ∀ k < j + 1, p k := fun k hk =>
  (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h k) fun e => e ▸ h'

/-! ### The least slack -/

/-- `m` becomes a column outside the tree of least slack. -/
theorem findLeast_spec (hn : s.nat "n" = n) (hd : ∃ j < n, s.natArray "d" j = 0) :
    Within findLeast s (6 * n + 3) fun s' => s'.nat "m" < n ∧ s.natArray "d" (s'.nat "m") = 0 ∧
      ∀ j < n, s.natArray "d" j = 0 → s.realArray "l" (s'.nat "m") ≤ s.realArray "l" j := by
  apply Within.of_wp
  rw [findLeast, wp_seq, wp_setNat]
  refine ⟨by omega, (Within.forLt (N := n) (c := 4) (fun j s' =>
    s'.natArray = s.natArray ∧ s'.realArray = s.realArray ∧
    ((s'.nat "m" = n ∧ ∀ k < j, s.natArray "d" k ≠ 0) ∨
      (s'.nat "m" < n ∧ s.natArray "d" (s'.nat "m") = 0 ∧ ∀ k < j, s.natArray "d" k = 0 →
        s.realArray "l" (s'.nat "m") ≤ s.realArray "l" k)))
    (by decide) (by simp [hn]) (by simp [hn]) ?_).wp (by omega) ?_⟩
  · rintro j s' hj hi hn' ⟨hA, hR, hI⟩
    apply Within.of_wp
    simp only [wp_cond, wp_setNat, wp_skip, Test.Holds, NatExpr.eval, RealExpr.eval, hA, hR, hi,
      hn']
    refine ⟨by omega, fun h0 => ⟨by omega, fun hm => ⟨by omega, ?_⟩, fun hm => ⟨by omega,
      fun hl => ⟨by omega, ?_⟩, fun hl => ⟨by omega, ?_⟩⟩⟩, fun h0 => ⟨by omega, ?_⟩⟩
    · refine ⟨by simp [hi], by simp [hn'], by simp [hA], by simp [hR], .inr ?_⟩
      simp only [Memory.nat_setNat, String.reduceEq, ite_true, ite_false]
      refine ⟨hj, h0, forall_lt_succ (fun k hk hk0 => ?_) fun _ => le_rfl⟩
      rcases hI with ⟨-, hI⟩ | ⟨hI, -⟩
      · exact absurd hk0 (hI k hk)
      · omega
    · refine ⟨by simp [hi], by simp [hn'], by simp [hA], by simp [hR], .inr ?_⟩
      simp only [Memory.nat_setNat, String.reduceEq, ite_true, ite_false]
      refine ⟨hj, h0, forall_lt_succ (fun k hk hk0 => ?_) fun _ => le_rfl⟩
      rcases hI with ⟨hI, -⟩ | ⟨-, -, hI⟩
      · exact absurd hI hm
      · exact hl.le.trans (hI k hk hk0)
    · refine ⟨trivial, trivial, by simp [hA], by simp [hR], .inr ?_⟩
      simp only [Memory.nat_setNat, String.reduceEq, ite_false]
      rcases hI with ⟨hI, -⟩ | ⟨h1, h2, hI⟩
      · exact absurd hI hm
      · exact ⟨h1, h2, forall_lt_succ hI fun _ => not_lt.1 hl⟩
    · refine ⟨trivial, trivial, by simp [hA], by simp [hR], ?_⟩
      simp only [Memory.nat_setNat, String.reduceEq, ite_false]
      exact hI.imp (fun h => ⟨h.1, forall_lt_succ h.2 h0⟩)
        fun h => ⟨h.1, h.2.1, forall_lt_succ h.2.2 fun h => absurd h h0⟩
  · rintro s' k' ⟨⟨-, -, hI⟩, -, -⟩ - -
    obtain ⟨j, hj, h0⟩ := hd
    rcases hI with ⟨-, hI⟩ | hI
    · exact absurd h0 (hI j hj)
    · exact hI

/-! ### The start of the tree -/

/-- The row `i` belongs to the root, no other column is in the tree, and the slacks are those of the
row `i`. -/
theorem startTree_spec {x : ℕ → ℝ} {i : ℕ} (hB : Base n x s) (hi : s.nat "i" = i) (hin : i < n) :
    Within startTree s (6 * n + 5) fun s' =>
      s'.natArray "c" = update (s.natArray "c") n i ∧ s'.natArray "d" n = 1 ∧
      ∀ j < n, s'.natArray "d" j = 0 ∧ s'.natArray "w" j = n ∧
        s'.realArray "l" j = s.realArray "u" i + s.realArray "v" j - entry n x i j := by
  apply Within.of_wp
  rw [startTree, wp_seq, wp_setNatArray]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setNatArray]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, (Within.forLt (N := n) (c := 4) (fun j s' =>
    s'.nat "i" = i ∧ s'.nat "o" = n * i + j ∧ s'.realArray "x" = x ∧
    s'.realArray "u" = s.realArray "u" ∧ s'.realArray "v" = s.realArray "v" ∧
    s'.natArray "c" = update (s.natArray "c") n i ∧ s'.natArray "d" n = 1 ∧
    ∀ k < j, s'.natArray "d" k = 0 ∧ s'.natArray "w" k = n ∧
      s'.realArray "l" k = s.realArray "u" i + s.realArray "v" k - entry n x i k)
    (by decide) (by simp [hB.size]) ?_ ?_).wp (by omega) ?_⟩
  · simp [hB.size, hB.matrix, hi, hB.offset i hin]
  · rintro j s' hj hj' hn' ⟨h1, h2, h3, h4, h5, h6, h7, hI⟩
    apply Within.of_wp
    simp only [wp_seq, wp_setNat, wp_setNatArray, wp_setRealArray]
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    simp only [NatExpr.eval, RealExpr.eval, Memory.nat_setNat, Memory.nat_setNatArray,
      Memory.nat_setRealArray, Memory.natArray_setNat, Memory.natArray_setNatArray,
      Memory.natArray_setRealArray, Memory.realArray_setNat, Memory.realArray_setNatArray,
      Memory.realArray_setRealArray, String.reduceEq, ite_true, ite_false, h1, h2, h3, h4, h5, h6,
      hj', hn']
    refine ⟨trivial, trivial, trivial, by omega, trivial, trivial, trivial, trivial,
      by rw [update_of_ne hj.ne', h7], forall_lt_succ (fun k hk => ?_) ?_⟩
    · simpa [hk.ne] using hI k hk
    · simp [entry]
  · rintro s' k' ⟨⟨-, -, -, -, -, h6, h7, hI⟩, -, -⟩ - -
    exact ⟨h6, h7, hI⟩

/-! ### The change of the potentials -/

/-- With `δ = l m`, the slacks outside the tree and the potentials of its rows lose `δ`, and the
potentials of its columns gain it. -/
theorem shiftPotentials_spec {i m : ℕ} (hn : s.nat "n" = n) (hi : s.nat "i" = i)
    (hm : s.nat "m" = m)
    (hinj : ∀ j < n, ∀ k < n, s.natArray "d" j ≠ 0 → s.natArray "d" k ≠ 0 →
      s.natArray "c" j = s.natArray "c" k → j = k)
    (hroot : ∀ j < n, s.natArray "d" j ≠ 0 → s.natArray "c" j ≠ i) :
    Within shiftPotentials s (5 * n + 4) fun s' =>
      (∀ j < n, s.natArray "d" j = 0 → s'.realArray "v" j = s.realArray "v" j ∧
        s'.realArray "l" j = s.realArray "l" j - s.realArray "l" m) ∧
      (∀ j < n, s.natArray "d" j ≠ 0 →
        s'.realArray "v" j = s.realArray "v" j + s.realArray "l" m) ∧
      (∀ r, (r = i ∨ ∃ k < n, s.natArray "d" k ≠ 0 ∧ s.natArray "c" k = r) →
        s'.realArray "u" r = s.realArray "u" r - s.realArray "l" m) ∧
      (∀ r, ¬ (r = i ∨ ∃ k < n, s.natArray "d" k ≠ 0 ∧ s.natArray "c" k = r) →
        s'.realArray "u" r = s.realArray "u" r) := by
  apply Within.of_wp
  rw [shiftPotentials, wp_seq, wp_setReal]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine (Within.forLt (N := n) (c := 3) (fun j s' =>
    s'.nat "i" = i ∧ s'.real "e" = s.realArray "l" m ∧
    s'.natArray "c" = s.natArray "c" ∧ s'.natArray "d" = s.natArray "d" ∧
    (∀ k, j ≤ k → s'.realArray "l" k = s.realArray "l" k ∧
      s'.realArray "v" k = s.realArray "v" k) ∧
    (∀ k < j, (s.natArray "d" k = 0 → s'.realArray "v" k = s.realArray "v" k ∧
        s'.realArray "l" k = s.realArray "l" k - s.realArray "l" m) ∧
      (s.natArray "d" k ≠ 0 → s'.realArray "v" k = s.realArray "v" k + s.realArray "l" m)) ∧
    (∀ r, (∃ k < j, s.natArray "d" k ≠ 0 ∧ s.natArray "c" k = r) →
      s'.realArray "u" r = s.realArray "u" r - s.realArray "l" m) ∧
    (∀ r, ¬ (∃ k < j, s.natArray "d" k ≠ 0 ∧ s.natArray "c" k = r) →
      s'.realArray "u" r = s.realArray "u" r))
    (by decide) (by simp [hn]) ?_ ?_).wp (by omega) ?_
  · simp [hi, hm]
  · rintro j s' hj hj' hn' ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    apply Within.of_wp
    simp only [wp_cond, wp_seq, wp_setRealArray, Test.Holds, NatExpr.eval, RealExpr.eval,
      Memory.nat_setNat, Memory.nat_setRealArray, Memory.natArray_setNat, Memory.real_setNat,
      Memory.real_setRealArray, Memory.natArray_setRealArray, Memory.realArray_setNat,
      Memory.realArray_setRealArray, String.reduceEq, ite_true, ite_false, h1, h2, h3, h4, hj', hn']
    refine ⟨by omega, fun h0 => ⟨by omega, trivial, trivial, trivial, trivial, trivial, trivial,
      fun k hk => ?_, forall_lt_succ (fun k hk => ?_) ?_, fun r hr => ?_, fun r hr => ?_⟩,
      fun h0 => ⟨by omega, by omega, trivial, trivial, trivial, trivial, trivial, trivial,
      fun k hk => ?_, forall_lt_succ (fun k hk => ?_) ?_, fun r hr => ?_, fun r hr => ?_⟩⟩
    · rw [update_of_ne (by omega)]; exact h5 k (by omega)
    · rw [update_of_ne hk.ne]; exact h6 k hk
    · rw [update_self, (h5 j le_rfl).1]
      exact ⟨fun _ => ⟨(h5 j le_rfl).2, rfl⟩, fun h => absurd h0 h⟩
    · obtain ⟨k, hk, hk0, hkr⟩ := hr
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h7 r ⟨k, hk, hk0, hkr⟩
      · exact absurd h0 hk0
    · exact h8 r fun ⟨k, hk, h⟩ => hr ⟨k, by omega, h⟩
    · rw [update_of_ne (by omega)]; exact h5 k (by omega)
    · rw [update_of_ne hk.ne]; exact h6 k hk
    · rw [update_self, (h5 j le_rfl).2]
      exact ⟨fun h => absurd h h0, fun _ => rfl⟩
    · obtain ⟨k, hk, hk0, hkr⟩ := hr
      by_cases hr : r = s.natArray "c" j
      · rw [hr, update_self, h8]
        rintro ⟨k', hk', hk0', hkr'⟩
        have := hinj k' (by omega) j hj hk0' h0 hkr'
        omega
      · rw [update_of_ne hr]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
        · exact h7 r ⟨k, hk, hk0, hkr⟩
        · exact absurd hkr.symm hr
    · rw [update_of_ne fun h => hr ⟨j, by omega, h0, h.symm⟩]
      exact h8 r fun ⟨k, hk, h⟩ => hr ⟨k, by omega, h⟩
  · rintro s' k' ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, -, -⟩ - hk'
    rw [wp_setRealArray]
    simp only [NatExpr.eval, RealExpr.eval, Memory.realArray_setRealArray, String.reduceEq,
      ite_true, ite_false, h1, h2]
    refine ⟨by omega, fun j hj => (h6 j hj).1, fun j hj => (h6 j hj).2, fun r hr => ?_,
      fun r hr => ?_⟩
    · by_cases hri : r = i
      · subst hri
        rw [update_self, h8]
        rintro ⟨k, hk, hk0, hkr⟩
        exact hroot k hk hk0 hkr
      · rw [update_of_ne hri]
        exact h7 r (hr.resolve_left hri)
    · rw [update_of_ne fun h => hr (.inl h)]
      exact h8 r fun h => hr (.inr h)

/-! ### The growth of the tree -/

/-- `m` enters the tree, and a column outside it whose slack for the row `a` of `m` is less than the
one it had takes this slack, and `m` as the column that gives it. -/
theorem growTree_spec {x : ℕ → ℝ} {m a : ℕ} (hB : Base n x s) (hm : s.nat "m" = m)
    (ha : s.natArray "c" m = a) (han : a < n) :
    Within growTree s (7 * n + 5) fun s' =>
      s'.natArray "d" = update (s.natArray "d") m 1 ∧
      (∀ j < n, s.natArray "d" j = 0 → j ≠ m →
        (s.realArray "u" a + s.realArray "v" j - entry n x a j < s.realArray "l" j ∧
          s'.realArray "l" j = s.realArray "u" a + s.realArray "v" j - entry n x a j ∧
          s'.natArray "w" j = m) ∨
        (s.realArray "l" j ≤ s.realArray "u" a + s.realArray "v" j - entry n x a j ∧
          s'.realArray "l" j = s.realArray "l" j ∧ s'.natArray "w" j = s.natArray "w" j)) ∧
      (∀ j < n, s.natArray "d" j ≠ 0 ∨ j = m → s'.natArray "w" j = s.natArray "w" j) := by
  have hd0 : ∀ j, update (s.natArray "d") m 1 j = 0 ↔ s.natArray "d" j = 0 ∧ j ≠ m := fun j => by
    by_cases h : j = m <;> simp [h]
  apply Within.of_wp
  rw [growTree, wp_seq, wp_setNatArray]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, (Within.forLt (N := n) (c := 5) (fun j s' =>
    s'.nat "m" = m ∧ s'.nat "q" = a ∧ s'.nat "o" = n * a + j ∧ s'.realArray "x" = x ∧
    s'.realArray "u" = s.realArray "u" ∧ s'.realArray "v" = s.realArray "v" ∧
    s'.natArray "d" = update (s.natArray "d") m 1 ∧
    (∀ k, j ≤ k → s'.realArray "l" k = s.realArray "l" k ∧
      s'.natArray "w" k = s.natArray "w" k) ∧
    (∀ k < j, (s.natArray "d" k = 0 → k ≠ m →
        (s.realArray "u" a + s.realArray "v" k - entry n x a k < s.realArray "l" k ∧
          s'.realArray "l" k = s.realArray "u" a + s.realArray "v" k - entry n x a k ∧
          s'.natArray "w" k = m) ∨
        (s.realArray "l" k ≤ s.realArray "u" a + s.realArray "v" k - entry n x a k ∧
          s'.realArray "l" k = s.realArray "l" k ∧ s'.natArray "w" k = s.natArray "w" k)) ∧
      (s.natArray "d" k ≠ 0 ∨ k = m → s'.natArray "w" k = s.natArray "w" k)))
    (by decide) (by simp [hB.size]) ?_ ?_).wp (by omega) ?_⟩
  · simp [hB.matrix, hm, ha, hB.offset a han]
  · rintro j s' hj hj' hn' ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    obtain ⟨hl, hw⟩ := h8 j le_rfl
    apply Within.of_wp
    simp only [wp_cond, wp_seq, wp_setRealArray, wp_setNatArray, wp_setNat, wp_skip, Test.Holds,
      NatExpr.eval, RealExpr.eval, Memory.nat_setNat, Memory.nat_setNatArray,
      Memory.nat_setRealArray, Memory.natArray_setNat, Memory.natArray_setNatArray,
      Memory.natArray_setRealArray, Memory.realArray_setNat, Memory.realArray_setNatArray,
      Memory.realArray_setRealArray, String.reduceEq, ite_true, ite_false, h1, h2, h3, h4, h5, h6,
      h7, hj', hn', hl, hd0]
    refine ⟨by omega, fun h0 => ⟨by omega, fun hlt => ⟨by omega, by omega, by omega, trivial,
      trivial, trivial, trivial, by omega, trivial, trivial, trivial, trivial, fun k hk => ?_,
      forall_lt_succ (fun k hk => ?_) ⟨fun _ _ => .inl ?_, fun h => ?_⟩⟩,
      fun hlt => ⟨by omega, by omega, trivial, trivial, trivial, trivial, by omega, trivial,
        trivial, trivial, trivial, fun k hk => h8 k (by omega), forall_lt_succ h9
        ⟨fun _ _ => .inr ⟨not_lt.1 hlt, hl, hw⟩, fun _ => hw⟩⟩⟩,
      fun h0 => ⟨by omega, by omega, trivial, trivial, trivial, trivial, by omega, trivial,
        trivial, trivial, trivial, fun k hk => h8 k (by omega), forall_lt_succ h9
        ⟨fun h h' => absurd ⟨h, h'⟩ h0, fun _ => hw⟩⟩⟩
    · rw [update_of_ne (by omega), update_of_ne (by omega)]; exact h8 k (by omega)
    · rw [update_of_ne hk.ne, update_of_ne hk.ne]; exact h9 k hk
    · rw [update_self, update_self]
      exact ⟨hlt, rfl, rfl⟩
    · exact absurd h (by rw [not_or, not_not]; exact h0)
  · rintro s' k' ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, -, -⟩ - hk'
    exact ⟨h7, fun j hj => (h9 j hj).1, fun j hj => (h9 j hj).2⟩

/-! ### The preparation -/

/-- An iteration of the first loop of `prepare`. -/
theorem prepare_row {x : ℕ → ℝ} {i : ℕ} (hn : s.nat "n" = n) (hx : s.realArray "x" = x)
    (hi : s.nat "i" = i) (ho : s.nat "o" = n * i) :
    Within ("r"⟦"i"⟧ ≔ "o" ;; "u"⟦"i"⟧ ≔ᵣ "x"⟪"o"⟫ᵣ ;;
      .forLt "j" "n" (.cond ("u"⟪"i"⟫ᵣ <ᵣ "x"⟪"o"⟫ᵣ) ("u"⟦"i"⟧ ≔ᵣ "x"⟪"o"⟫ᵣ) .skip ;;
        "o" ≔ .succ "o")) s (5 * n + 4) fun s' =>
      s'.nat "o" = n * i + n ∧ s'.natArray "r" = update (s.natArray "r") i (n * i) ∧
      (∀ a, a ≠ i → s'.realArray "u" a = s.realArray "u" a) ∧
      ∀ j < n, entry n x i j ≤ s'.realArray "u" i := by
  apply Within.of_wp
  rw [wp_seq, wp_setNatArray]
  refine ⟨by omega, ?_⟩
  rw [wp_seq, wp_setRealArray]
  refine ⟨by omega, (Within.forLt (N := n) (c := 3) (fun j s' =>
    s'.nat "i" = i ∧ s'.nat "o" = n * i + j ∧ s'.realArray "x" = x ∧
    s'.natArray "r" = update (s.natArray "r") i (n * i) ∧
    (∀ a, a ≠ i → s'.realArray "u" a = s.realArray "u" a) ∧
    ∀ k < j, entry n x i k ≤ s'.realArray "u" i)
    (by decide) (by simp [hn]) ?_ ?_).wp (by omega) ?_⟩
  · simp +contextual [hi, ho, hx]
  · rintro j s' hj hj' hn' ⟨h1, h2, h3, h4, h5, h6⟩
    apply Within.of_wp
    simp only [wp_cond, wp_seq, wp_setRealArray, wp_setNat, wp_skip, Test.Holds, NatExpr.eval,
      RealExpr.eval, Memory.nat_setNat, Memory.nat_setRealArray, Memory.natArray_setNat,
      Memory.natArray_setRealArray, Memory.realArray_setNat, Memory.realArray_setRealArray,
      String.reduceEq, ite_true, ite_false, h1, h2, h3, h4, hj', hn']
    refine ⟨by omega, fun hlt => ⟨by omega, by omega, trivial, trivial, trivial, by omega, trivial,
      trivial, fun a ha => ?_, forall_lt_succ (fun k hk => ?_) ?_⟩,
      fun hlt => ⟨by omega, by omega, trivial, trivial, trivial, by omega, trivial, trivial, h5,
        forall_lt_succ h6 (not_lt.1 hlt)⟩⟩
    · rw [update_of_ne ha]; exact h5 a ha
    · rw [update_self]; exact (h6 k hk).trans hlt.le
    · rw [update_self]; exact le_rfl
  · rintro s' k' ⟨⟨h1, h2, h3, h4, h5, h6⟩, -, -⟩ - -
    exact ⟨h2, h4, h5, h6⟩

/-- After `prepare`, the potentials are feasible and every column is free. -/
theorem prepare_spec {x : ℕ → ℝ} (hn : s.nat "n" = n) (hx : s.realArray "x" = x) :
    Within prepare s ((5 * n + 4 + 2) * n + 4 * n + 5) fun s' => Base n x s' ∧
      Feasible n (entry n x) (s'.realArray "u") (s'.realArray "v") ∧
      ∀ j < n, s'.natArray "c" j = n := by
  apply Within.of_wp
  rw [prepare, wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine (Within.forLt (N := n) (c := 5 * n + 4) (fun i s' =>
    s'.nat "o" = n * i ∧ s'.realArray "x" = x ∧ (∀ a < i, s'.natArray "r" a = n * a) ∧
    ∀ a < i, ∀ j < n, entry n x a j ≤ s'.realArray "u" a)
    (by decide) (by simp [hn]) (by simp [hx]) ?_).wp (by omega) ?_
  · rintro i s' hi hi' hn' ⟨h1, h2, h3, h4⟩
    refine (prepare_row hn' h2 hi' h1).frame.mono le_rfl ?_
    rintro s'' ⟨⟨g1, g2, g3, g4⟩, hf⟩
    refine ⟨(hf.nat _ (by decide)).trans hi', (hf.nat _ (by decide)).trans hn', ?_⟩
    simp only [Memory.nat_setNat, Memory.natArray_setNat, Memory.realArray_setNat, String.reduceEq,
      ite_false]
    refine ⟨by rw [g1, Nat.mul_succ], (hf.realArray _ (by decide)).trans h2,
      forall_lt_succ (fun a ha => ?_) ?_, forall_lt_succ (fun a ha => ?_) g4⟩
    · rw [g2, update_of_ne ha.ne, h3 a ha]
    · rw [g2, update_self]
    · rw [g3 a ha.ne]; exact h4 a ha
  · rintro s₁ k₁ ⟨⟨h1, h2, h3, h4⟩, hn₁, -⟩ - hk₁
    refine (Within.forLt (N := n) (c := 2) (fun j s' =>
      s'.realArray "x" = x ∧ s'.realArray "u" = s₁.realArray "u" ∧
      s'.natArray "r" = s₁.natArray "r" ∧
      ∀ k < j, s'.realArray "v" k = 0 ∧ s'.natArray "c" k = n)
      (by decide) hn₁ (by simp [h2]) ?_).wp (by omega) ?_
    · rintro j s' hj hj' hn' ⟨g1, g2, g3, g4⟩
      apply Within.of_wp
      simp only [wp_seq, wp_setRealArray, wp_setNatArray, NatExpr.eval, RealExpr.eval,
        Memory.nat_setNatArray, Memory.nat_setRealArray, Memory.natArray_setNat,
        Memory.natArray_setNatArray, Memory.natArray_setRealArray, Memory.realArray_setNat,
        Memory.realArray_setNatArray, Memory.realArray_setRealArray, String.reduceEq, ite_true,
        ite_false, g1, g2, g3, hj', hn']
      refine ⟨by omega, by omega, trivial, trivial, trivial, trivial, trivial,
        forall_lt_succ (fun k hk => ?_) ?_⟩
      · rw [update_of_ne hk.ne, update_of_ne hk.ne]; exact g4 k hk
      · rw [update_self, update_self]; exact ⟨rfl, rfl⟩
    · rintro s' k' ⟨⟨g1, g2, g3, g4⟩, hn', -⟩ - -
      refine ⟨⟨hn', g1, fun i hi => by rw [g3, h3 i hi]⟩, fun i hi j hj => ?_,
        fun j hj => (g4 j hj).2⟩
      rw [g2, (g4 j hj).1, add_zero]
      exact h4 i hi j hj

/-! ### The inversion -/

/-- `p` becomes the inverse of `c`. -/
theorem invert_spec (hn : s.nat "n" = n)
    (hinj : ∀ j < n, ∀ k < n, s.natArray "c" j = s.natArray "c" k → j = k) :
    Within invert s (3 * n + 2) fun s' => ∀ j < n, s'.natArray "p" (s.natArray "c" j) = j := by
  refine (Within.forLt (N := n) (c := 1) (fun j s' => s'.natArray "c" = s.natArray "c" ∧
    ∀ k < j, s'.natArray "p" (s.natArray "c" k) = k) (by decide) hn (by simp) ?_).mono le_rfl
    fun s' h => h.1.2
  rintro j s' hj hj' hn' ⟨h1, h2⟩
  apply Within.of_wp
  simp only [wp_setNatArray, NatExpr.eval, Memory.nat_setNatArray,
    Memory.natArray_setNat, Memory.natArray_setNatArray, String.reduceEq, ite_true, ite_false, h1,
    hj', hn']
  refine ⟨by omega, trivial, trivial, trivial, forall_lt_succ (fun k hk => ?_) (update_self ..)⟩
  rw [update_of_ne fun h => hk.ne (hinj k (by omega) j hj h)]
  exact h2 k hk

end External.PapadimitriouSteiglitz1982
