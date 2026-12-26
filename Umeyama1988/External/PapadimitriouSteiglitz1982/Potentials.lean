module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # The Hungarian method: potentials, matchings and the alternating tree

The mathematics of the method, on functions of natural numbers, as the arrays of the program hold
them. The rows and the columns are the numbers below `n`, and the number `n` is an additional
column, the root, to which the row that is being inserted belongs. The function `q` gives the row of
each column, with the value `n` for a free column.

* `Feasible`: `X i j ≤ u i + v j` for all `i` and `j`: `u` and `v` are potentials.
* `Matching`: `q` matches the rows below `m` with columns other than the hole `h`, along tight
  entries, those with `X i j = u i + v j`.
* `Tree`: the alternating tree of the row `i`. The columns `j` with `t j = 1` are in the tree, `w j`
  is the column whose row reaches `j`, and `d j` is the least slack `u r + v j - X r j` of a column
  `j` outside the tree over the rows `r` of the tree.
* `Path`: the path of the tree from the root to a free column, while the rows move along it. -/

@[expose] public section

namespace External.PapadimitriouSteiglitz1982

open Finset Function

variable {n m h i c : ℕ} {X : ℕ → ℕ → ℝ} {u v d u' v' d' : ℕ → ℝ} {q w t w' : ℕ → ℕ} {ρ : ℕ → ℕ}

/-- `u` and `v` are potentials: their sums bound the entries from above. -/
def Feasible (n : ℕ) (X : ℕ → ℕ → ℝ) (u v : ℕ → ℝ) : Prop :=
  ∀ i < n, ∀ j < n, X i j ≤ u i + v j

/-- `q` matches the rows below `m` with columns other than `h`, along tight entries. -/
structure Matching (n m h : ℕ) (X : ℕ → ℕ → ℝ) (u v : ℕ → ℝ) (q : ℕ → ℕ) : Prop where
  lt : ∀ j ≤ n, j ≠ h → q j = n ∨ q j < m
  inj : ∀ j ≤ n, ∀ k ≤ n, j ≠ h → k ≠ h → q j < n → q j = q k → j = k
  surj : ∀ r < m, ∃ j ≤ n, j ≠ h ∧ q j = r
  tight : ∀ j < n, j ≠ h → q j < n → u (q j) + v j = X (q j) j

/-- With no row matched, every column is free. -/
theorem Matching.empty (hq : ∀ j < n, q j = n) : Matching n 0 n X u v q where
  lt j hj hjn := .inl (hq j (by omega))
  inj j hj k hk hjn hkn hqj := absurd (hq j (by omega)) (by omega)
  surj r hr := absurd hr (Nat.not_lt_zero r)
  tight j hj hjn hqj := absurd (hq j hj) (by omega)

/-- The row `m` enters at the root, and the hole moves to a free column. -/
theorem Matching.insert (H : Matching n m n X u v q) (hm : m < n) (hroot : q n = m) (hh : h < n)
    (hfree : q h = n) : Matching n (m + 1) h X u v q where
  lt j hj hjh := by
    rcases hj.lt_or_eq with hj' | rfl
    · rcases H.lt j hj hj'.ne with h | h
      · exact .inl h
      · exact .inr (by omega)
    · exact .inr (by omega)
  inj j hj k hk hjh hkh hqj hjk := by
    rcases hj.lt_or_eq with hj' | rfl <;> rcases hk.lt_or_eq with hk' | rfl
    · exact H.inj j hj k hk hj'.ne hk'.ne hqj hjk
    · rcases H.lt j hj hj'.ne with h | h <;> omega
    · rcases H.lt k hk hk'.ne with h | h <;> omega
    · rfl
  surj r hr := by
    rcases (Nat.lt_succ_iff.1 hr).lt_or_eq with hr' | rfl
    · obtain ⟨j, hj, hjn, hq⟩ := H.surj r hr'
      exact ⟨j, hj, fun hjh => by subst hjh; omega, hq⟩
    · exact ⟨n, le_rfl, hh.ne', hroot⟩
  tight j hj hjh hqj := H.tight j hj hj.ne hqj

/-- A step of the augmentation: the hole `h` takes the row of the column `k`, and `k` becomes the
hole. -/
theorem Matching.shift (H : Matching n m h X u v q) (hh : h < n) {k : ℕ} (hk : k ≤ n) (hkh : k ≠ h)
    (hqk : q k < n) (ht : u (q k) + v h = X (q k) h) :
    Matching n m k X u v (update q h (q k)) where
  lt j hj hjk := by
    by_cases hjh : j = h
    · subst hjh; simpa using H.lt k hk hkh
    · simpa [hjh] using H.lt j hj hjh
  inj a ha b hb hak hbk := by
    by_cases hah : a = h <;> by_cases hbh : b = h
    · intros; rw [hah, hbh]
    · subst hah
      simp only [update_self, update_of_ne hbh]
      exact fun _ hq => absurd (H.inj k hk b hb hkh hbh hqk hq) (Ne.symm hbk)
    · subst hbh
      simp only [update_self, update_of_ne hah]
      exact fun hq' hq => absurd (H.inj a ha k hk hah hkh hq' hq) hak
    · simpa [hah, hbh] using H.inj a ha b hb hah hbh
  surj r hr := by
    obtain ⟨j, hj, hjh, hq⟩ := H.surj r hr
    by_cases hjk : j = k
    · subst hjk; exact ⟨h, hh.le, Ne.symm hkh, by simpa using hq⟩
    · exact ⟨j, hj, hjk, by simpa [hjh] using hq⟩
  tight j hj hjk hqj := by
    by_cases hjh : j = h
    · subst hjh; simpa using ht
    · simp only [update_of_ne hjh] at hqj ⊢
      exact H.tight j hj hjh hqj

/-- When all rows are matched, so are all columns. -/
theorem Matching.lt_of_full (H : Matching n n n X u v q) {j : ℕ} (hj : j < n) : q j < n := by
  choose! f hf using H.surj
  have hmaps : ∀ r ∈ range n, f r ∈ range n := fun r hr => by
    have := hf r (mem_range.1 hr)
    exact mem_range.2 (by omega)
  have hinj : Set.InjOn f (range n) := fun a ha b hb hab => by
    rw [← (hf a (by simpa using ha)).2.2, ← (hf b (by simpa using hb)).2.2, hab]
  obtain ⟨r, hr, rfl⟩ := surj_on_of_inj_on_of_card_le (fun r _ => f r) hmaps
    (fun a b ha hb => hinj (by simpa using ha) (by simpa using hb)) le_rfl j (mem_range.2 hj)
  rw [(hf r (mem_range.1 hr)).2.2]
  exact mem_range.1 hr

/-- The alternating tree of the row `i`, which holds the root and `c` other columns. The numbers `ρ`
increase along the tree. -/
structure Tree (n i : ℕ) (X : ℕ → ℕ → ℝ) (u v : ℕ → ℝ) (q : ℕ → ℕ) (d : ℕ → ℝ) (w t ρ : ℕ → ℕ)
    (c : ℕ) : Prop where
  row_lt : i < n
  feasible : Feasible n X u v
  root : q n = i
  matching : Matching n i n X u v q
  flag : ∀ j ≤ n, t j = 0 ∨ t j = 1
  root_mem : t n = 1
  matched : ∀ j < n, t j = 1 → q j < n
  way : ∀ j < n, w j ≤ n ∧ t (w j) = 1
  tight : ∀ j < n, t j = 1 → u (q (w j)) + v j = X (q (w j)) j
  slack_eq : ∀ j < n, t j = 0 → d j = u (q (w j)) + v j - X (q (w j)) j
  slack_le : ∀ j < n, t j = 0 → ∀ k ≤ n, t k = 1 → d j ≤ u (q k) + v j - X (q k) j
  rank_lt : ∀ j < n, t j = 1 → ρ (w j) < ρ j
  rank_le : ∀ j ≤ n, t j = 1 → ρ j ≤ c
  card : #{j ∈ range n | t j = 1} = c

namespace Tree

theorem row_lt' (T : Tree n i X u v q d w t ρ c) {k : ℕ} (hk : k ≤ n) (ht : t k = 1) : q k < n := by
  rcases hk.lt_or_eq with hk | rfl
  · exact T.matched k hk ht
  · rw [T.root]; exact T.row_lt

/-- The tree at the start: the root only. -/
theorem start (hi : i < n) (hf : Feasible n X u v) (hroot : q n = i) (hm : Matching n i n X u v q)
    (ht : ∀ j < n, t j = 0) (htn : t n = 1) (hw : ∀ j < n, w j = n)
    (hd : ∀ j < n, d j = u i + v j - X i j) : Tree n i X u v q d w t (fun _ => 0) 0 where
  row_lt := hi
  feasible := hf
  root := hroot
  matching := hm
  flag j hj := by
    rcases hj.lt_or_eq with hj | rfl
    · exact .inl (ht j hj)
    · exact .inr htn
  root_mem := htn
  matched j hj h := absurd (ht j hj) (by omega)
  way j hj := by simp [hw j hj, htn]
  tight j hj h := absurd (ht j hj) (by omega)
  slack_eq j hj _ := by rw [hw j hj, hroot, hd j hj]
  slack_le j hj _ k hk hk1 := by
    rcases hk.lt_or_eq with hk | rfl
    · exact absurd (ht k hk) (by omega)
    · rw [hroot, hd j hj]
  rank_lt j hj h := absurd (ht j hj) (by omega)
  rank_le _ _ _ := le_rfl
  card := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro j hj
    rw [ht j (mem_range.1 hj)]
    omega

/-- Some column is outside the tree, since the columns of the tree have distinct rows. -/
theorem exists_outside (T : Tree n i X u v q d w t ρ c) : ∃ j < n, t j = 0 := by
  by_contra! hall
  have ht : ∀ j < n, t j = 1 := fun j hj => (T.flag j hj.le).resolve_left (hall j hj)
  have hmaps : ∀ j ∈ range n, q j ∈ range i := fun j hj => by
    have hj := mem_range.1 hj
    have h1 := T.matched j hj (ht j hj)
    rcases T.matching.lt j hj.le hj.ne with h | h
    · omega
    · exact mem_range.2 h
  have hle := card_le_card_of_injOn q hmaps fun a ha b hb hab => by
    have ha : a < n := by simpa using ha
    have hb : b < n := by simpa using hb
    exact T.matching.inj a ha.le b hb.le ha.ne hb.ne (T.matched a ha (ht a ha)) hab
  have := T.row_lt
  simp only [card_range] at hle
  omega

theorem lt_size (T : Tree n i X u v q d w t ρ c) : c < n := by
  obtain ⟨j, hj, h0⟩ := T.exists_outside
  rw [← T.card]
  calc #{j ∈ range n | t j = 1} < #(range n) := by
        refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
        have := (mem_filter.1 (h (mem_range.2 hj))).2
        omega
    _ = n := card_range n

theorem slack_nonneg (T : Tree n i X u v q d w t ρ c) {j : ℕ} (hj : j < n) (h : t j = 0) :
    0 ≤ d j := by
  have hw := T.way j hj
  have := T.feasible _ (T.row_lt' hw.1 hw.2) j hj
  rw [T.slack_eq j hj h]
  linarith

/-- The change of the potentials by the least slack `δ`: the rows of the tree lose `δ`, the columns
of the tree gain it. -/
theorem update (T : Tree n i X u v q d w t ρ c) {δ : ℝ} (h0 : 0 ≤ δ)
    (hmin : ∀ j < n, t j = 0 → δ ≤ d j)
    (hu : ∀ r < n, (∃ k ≤ n, t k = 1 ∧ q k = r) → u' r = u r - δ)
    (hu' : ∀ r < n, (¬ ∃ k ≤ n, t k = 1 ∧ q k = r) → u' r = u r)
    (hv : ∀ j < n, t j = 1 → v' j = v j + δ) (hv' : ∀ j < n, t j = 0 → v' j = v j)
    (hd : ∀ j < n, t j = 0 → d' j = d j - δ) : Tree n i X u' v' q d' w t ρ c := by
  have hrow : ∀ k ≤ n, t k = 1 → u' (q k) = u (q k) - δ := fun k hk h1 =>
    hu _ (T.row_lt' hk h1) ⟨k, hk, h1, rfl⟩
  exact {
    row_lt := T.row_lt
    feasible := fun r hr j hj => by
      have hf := T.feasible r hr j hj
      by_cases hin : ∃ k ≤ n, t k = 1 ∧ q k = r
      · rw [hu r hr hin]
        rcases T.flag j hj.le with h | h
        · obtain ⟨k, hk, h1, rfl⟩ := hin
          have h2 := T.slack_le j hj h k hk h1
          have h3 := hmin j hj h
          rw [hv' j hj h]
          linarith
        · rw [hv j hj h]; linarith
      · rw [hu' r hr hin]
        rcases T.flag j hj.le with h | h
        · rw [hv' j hj h]; exact hf
        · rw [hv j hj h]; linarith
    root := T.root
    matching := {
      lt := T.matching.lt
      inj := T.matching.inj
      surj := T.matching.surj
      tight := fun j hj hjn hq => by
        have h2 := T.matching.tight j hj hjn hq
        rcases T.flag j hj.le with h | h
        · rw [hv' j hj h, hu' _ hq, h2]
          rintro ⟨k, hk, h1, hkq⟩
          rcases hk.lt_or_eq with hk' | rfl
          · have := T.matching.inj k hk j hj.le hk'.ne hjn (by omega) hkq
            subst this; omega
          · rw [T.root] at hkq
            rcases T.matching.lt j hj.le hjn with h3 | h3 <;> omega
        · rw [hv j hj h, hrow j hj.le h, ← h2]; ring }
    flag := T.flag
    root_mem := T.root_mem
    matched := T.matched
    way := T.way
    tight := fun j hj h => by
      have hw := T.way j hj
      rw [hrow _ hw.1 hw.2, hv j hj h, ← T.tight j hj h]; ring
    slack_eq := fun j hj h => by
      have hw := T.way j hj
      rw [hd j hj h, T.slack_eq j hj h, hrow _ hw.1 hw.2, hv' j hj h]; ring
    slack_le := fun j hj h k hk h1 => by
      have := T.slack_le j hj h k hk h1
      rw [hd j hj h, hrow k hk h1, hv' j hj h]; linarith
    rank_lt := T.rank_lt
    rank_le := T.rank_le
    card := T.card }

/-- A matched column of slack `0` enters the tree, and the slacks take its row into account. -/
theorem add (T : Tree n i X u v q d w t ρ c) (hh : h < n) (ht : t h = 0) (hd0 : d h = 0)
    (hq : q h < n)
    (hnew : ∀ j < n, t j = 0 → j ≠ h → (u (q h) + v j - X (q h) j < d j ∧
      d' j = u (q h) + v j - X (q h) j ∧ w' j = h) ∨
      (d j ≤ u (q h) + v j - X (q h) j ∧ d' j = d j ∧ w' j = w j))
    (hold : ∀ j < n, t j = 1 ∨ j = h → w' j = w j) :
    Tree n i X u v q d' w' (Function.update t h 1) (Function.update ρ h (c + 1)) (c + 1) := by
  have hmem : ∀ {k}, t k = 1 → k ≠ h := fun hk hkh => by subst hkh; omega
  have hflag : ∀ j, Function.update t h 1 j = 1 ↔ j = h ∨ t j = 1 := fun j => by
    by_cases hj : j = h <;> simp [hj]
  have hflag0 : ∀ j, Function.update t h 1 j = 0 ↔ j ≠ h ∧ t j = 0 := fun j => by
    by_cases hj : j = h <;> simp [hj]
  have hwh := T.way h hh
  exact {
    row_lt := T.row_lt
    feasible := T.feasible
    root := T.root
    matching := T.matching
    flag := fun j hj => by
      by_cases hjh : j = h
      · simp [hjh]
      · simpa [hjh] using T.flag j hj
    root_mem := by simpa [hh.ne'] using T.root_mem
    matched := fun j hj h1 => by
      rcases (hflag j).1 h1 with rfl | h1
      · exact hq
      · exact T.matched j hj h1
    way := fun j hj => by
      rw [hflag]
      rcases T.flag j hj.le with h0 | h0
      · by_cases hjh : j = h
        · rw [hold j hj (.inr hjh)]; exact ⟨(T.way j hj).1, .inr (T.way j hj).2⟩
        · rcases hnew j hj h0 hjh with ⟨-, -, e⟩ | ⟨-, -, e⟩
          · rw [e]; exact ⟨hh.le, .inl rfl⟩
          · rw [e]; exact ⟨(T.way j hj).1, .inr (T.way j hj).2⟩
      · rw [hold j hj (.inl h0)]; exact ⟨(T.way j hj).1, .inr (T.way j hj).2⟩
    tight := fun j hj h1 => by
      rcases (hflag j).1 h1 with rfl | h1
      · have := T.slack_eq j hh ht
        rw [hold j hj (.inr rfl)]; linarith
      · rw [hold j hj (.inl h1)]; exact T.tight j hj h1
    slack_eq := fun j hj h1 => by
      obtain ⟨hjh, h0⟩ := (hflag0 j).1 h1
      rcases hnew j hj h0 hjh with ⟨-, e, e'⟩ | ⟨-, e, e'⟩
      · rw [e, e']
      · rw [e, e']; exact T.slack_eq j hj h0
    slack_le := fun j hj h1 k hk hk1 => by
      obtain ⟨hjh, h0⟩ := (hflag0 j).1 h1
      rcases (hflag k).1 hk1 with rfl | hk1
      · rcases hnew j hj h0 hjh with ⟨-, e, -⟩ | ⟨e', e, -⟩
        · rw [e]
        · rw [e]; exact e'
      · have := T.slack_le j hj h0 k hk hk1
        rcases hnew j hj h0 hjh with ⟨e', e, -⟩ | ⟨-, e, -⟩
        · rw [e]; linarith
        · rw [e]; exact this
    rank_lt := fun j hj h1 => by
      rcases (hflag j).1 h1 with rfl | h1
      · rw [hold j hj (.inr rfl), Function.update_self, Function.update_of_ne (hmem hwh.2)]
        exact Nat.lt_succ_of_le (T.rank_le _ hwh.1 hwh.2)
      · have hw := T.way j hj
        rw [hold j hj (.inl h1), Function.update_of_ne (hmem h1), Function.update_of_ne (hmem hw.2)]
        exact T.rank_lt j hj h1
    rank_le := fun j hj h1 => by
      by_cases hjh : j = h
      · simp [hjh]
      · rw [Function.update_of_ne hjh]
        exact (T.rank_le j hj (((hflag j).1 h1).resolve_left hjh)).trans (Nat.le_succ c)
    card := by
      have : {j ∈ range n | Function.update t h 1 j = 1} = insert h {j ∈ range n | t j = 1} := by
        ext j
        simp only [mem_filter, mem_range, mem_insert, hflag]
        constructor
        · rintro ⟨hj, h | h⟩
          exacts [.inl h, .inr ⟨hj, h⟩]
        · rintro (rfl | ⟨hj, h⟩)
          exacts [⟨hh, .inl rfl⟩, ⟨hj, .inr h⟩]
      rw [this, card_insert_of_notMem (by simp [ht]), T.card] }

end Tree

/-- The state of the augmentation with the hole `h`: the columns of the path that remain have the
rows `q` that they had at its start. The columns of the path are those with `t = 1`. -/
structure Path (n m h : ℕ) (X : ℕ → ℕ → ℝ) (u v : ℕ → ℝ) (q w t ρ q' : ℕ → ℕ) : Prop where
  hole_le : h ≤ n
  hole_mem : t h = 1
  matching : Matching n m h X u v q'
  way : ∀ j < n, t j = 1 → w j ≤ n ∧ t (w j) = 1 ∧ ρ (w j) < ρ j ∧ q (w j) < n ∧
    u (q (w j)) + v j = X (q (w j)) j
  same : ∀ k ≤ n, t k = 1 → ρ k < ρ h → q' k = q k

/-- The path starts at a free column of slack `0`. -/
theorem Tree.path (T : Tree n i X u v q d w t ρ c) (hh : h < n) (ht : t h = 0) (hd0 : d h = 0)
    (hq : q h = n) :
    Path n (i + 1) h X u v q w (Function.update t h 1) (Function.update ρ h (c + 1)) q where
  hole_le := hh.le
  hole_mem := by simp
  matching := T.matching.insert T.row_lt T.root hh hq
  way j hj h1 := by
    have hw := T.way j hj
    have hwh : w j ≠ h := fun e => by rw [e] at hw; omega
    refine ⟨hw.1, by simpa [hwh] using hw.2, ?_, T.row_lt' hw.1 hw.2, ?_⟩
    · rw [Function.update_of_ne hwh]
      by_cases hjh : j = h
      · subst hjh
        simpa using Nat.lt_succ_of_le (T.rank_le _ hw.1 hw.2)
      · rw [Function.update_of_ne hjh] at h1 ⊢
        exact T.rank_lt j hj h1
    · by_cases hjh : j = h
      · subst hjh
        have := T.slack_eq j hj ht
        linarith
      · rw [Function.update_of_ne hjh] at h1
        exact T.tight j hj h1
  same _ _ _ _ := rfl

/-- The hole moves along the path towards the root. -/
theorem Path.step {q' : ℕ → ℕ} (P : Path n m h X u v q w t ρ q') (hh : h < n) :
    Path n m (w h) X u v q w t ρ (Function.update q' h (q' (w h))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := P.way h hh P.hole_mem
  have hne : w h ≠ h := fun e => by rw [e] at h3; omega
  have hq := P.same _ h1 h2 h3
  refine ⟨h1, h2, P.matching.shift hh h1 hne (hq ▸ h4) (hq ▸ h5), P.way, fun k hk hk1 hlt => ?_⟩
  have hkh : k ≠ h := fun e => by subst e; omega
  rw [Function.update_of_ne hkh]
  exact P.same k hk hk1 (hlt.trans h3)

/-- Potentials certify optimality: when every row is matched along tight entries, the matching has
the largest sum. -/
theorem Matching.isMaximum (hf : Feasible n X u v) (H : Matching n n n X u v q)
    {p : ℕ → ℕ} (hp : ∀ j < n, p (q j) = j) :
    ∃ σ : Equiv.Perm (Fin n), (∀ r : Fin n, p r = σ r) ∧
      ∀ τ : Equiv.Perm (Fin n), ∑ r : Fin n, X r (τ r) ≤ ∑ r : Fin n, X r (σ r) := by
  have hcol : ∀ r < n, p r < n ∧ q (p r) = r := fun r hr => by
    obtain ⟨j, hj, hjn, rfl⟩ := H.surj r hr
    have hj' : j < n := lt_of_le_of_ne hj hjn
    rw [hp j hj']
    exact ⟨hj', rfl⟩
  let f : Fin n → Fin n := fun r => ⟨p r, (hcol r r.2).1⟩
  have hinj : Function.Injective f := fun a b hab => Fin.ext <| by
    rw [← (hcol a a.2).2, ← (hcol b b.2).2, show p a = p b from congrArg Fin.val hab]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hσ : ∀ r : Fin n, p r = σ r := fun r => rfl
  refine ⟨σ, hσ, fun τ => ?_⟩
  have hsum : ∀ τ : Equiv.Perm (Fin n), ∑ r : Fin n, (u r + v (τ r)) =
      ∑ r : Fin n, u r + ∑ r : Fin n, v r := fun τ => by
    rw [sum_add_distrib, Equiv.sum_comp τ fun r : Fin n => v r]
  calc ∑ r : Fin n, X r (τ r) ≤ ∑ r : Fin n, (u r + v (τ r)) :=
        sum_le_sum fun r _ => hf r r.2 _ (τ r).2
    _ = ∑ r : Fin n, (u r + v (σ r)) := by rw [hsum, hsum]
    _ = ∑ r : Fin n, X r (σ r) := sum_congr rfl fun r _ => by
        obtain ⟨h1, h2⟩ := hcol r r.2
        have := H.tight (p r) h1 h1.ne (by rw [h2]; exact r.2)
        rwa [h2, hσ r] at this

end External.PapadimitriouSteiglitz1982
