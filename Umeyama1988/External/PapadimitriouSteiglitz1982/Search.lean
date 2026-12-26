module

public import Umeyama1988.External.PapadimitriouSteiglitz1982.Loops

/-! # The Hungarian method: the insertion of a row

The search for a free column grows the alternating tree of the row, by one column in each iteration,
and the augmentation then moves the rows of the columns of a path of the tree. -/

@[expose] public section

namespace External.PapadimitriouSteiglitz1982

open AlgorithmAnalysis.RAM Function

variable {n i : ℕ} {x : ℕ → ℝ} {s : Memory}

/-- The arrays hold the alternating tree of the row `i`, with `c` columns other than the root. -/
def HoldsTree (n : ℕ) (x : ℕ → ℝ) (i c : ℕ) (s : Memory) : Prop :=
  Base n x s ∧ s.nat "i" = i ∧ ∃ ρ, Tree n i (entry n x) (s.realArray "u") (s.realArray "v")
    (s.natArray "c") (s.realArray "l") (s.natArray "w") (s.natArray "d") ρ c

/-- The register `m` holds a free column that a path of tight entries joins to the root. -/
def HoldsPath (n : ℕ) (x : ℕ → ℝ) (i : ℕ) (s : Memory) : Prop :=
  Base n x s ∧ Feasible n (entry n x) (s.realArray "u") (s.realArray "v") ∧
    ∃ q t ρ, Path n (i + 1) (s.nat "m") (entry n x) (s.realArray "u") (s.realArray "v") q
      (s.natArray "w") t ρ (s.natArray "c") ∧ ρ (s.nat "m") ≤ n

/-- The rows below `i` are matched along tight entries. -/
def HoldsRows (n : ℕ) (x : ℕ → ℝ) (i : ℕ) (s : Memory) : Prop :=
  Base n x s ∧ Feasible n (entry n x) (s.realArray "u") (s.realArray "v") ∧
    Matching n i n (entry n x) (s.realArray "u") (s.realArray "v") (s.natArray "c")

/-- After `startTree`, the arrays hold the tree with the root only. -/
theorem startTree_holds (hs : HoldsRows n x i s) (hi : s.nat "i" = i) (hin : i < n) :
    Within startTree s (6 * n + 5) (HoldsTree n x i 0) := by
  obtain ⟨hB, hf, hM⟩ := hs
  refine (startTree_spec hB hi hin).frame.mono le_rfl ?_
  rintro s' ⟨⟨h1, h2, h3⟩, hF⟩
  refine ⟨hB.frame hF (by decide) (by decide) (by decide), (hF.nat _ (by decide)).trans hi,
    fun _ => 0, ?_⟩
  rw [hF.realArray "u" (by decide), hF.realArray "v" (by decide), h1]
  have hc : ∀ j, j ≠ n → update (s.natArray "c") n i j = s.natArray "c" j := fun j hj =>
    update_of_ne hj ..
  refine Tree.start hin hf (update_self ..) ?_ (fun j hj => (h3 j hj).1) h2
    (fun j hj => (h3 j hj).2.1) fun j hj => (h3 j hj).2.2
  exact {
    lt := fun j hj hjn => by rw [hc j hjn]; exact hM.lt j hj hjn
    inj := fun j hj k hk hjn hkn => by rw [hc j hjn, hc k hkn]; exact hM.inj j hj k hk hjn hkn
    surj := fun r hr => by
      obtain ⟨j, hj, hjn, h⟩ := hM.surj r hr
      exact ⟨j, hj, hjn, by rw [hc j hjn, h]⟩
    tight := fun j hj hjn => by rw [hc j hjn]; exact hM.tight j hj hjn }

/-- After `tighten`, the arrays hold the tree with the same columns, and `m` is a column outside the
tree of slack `0`. -/
theorem tighten_holds {c : ℕ} (hs : HoldsTree n x i c s) :
    Within tighten s (11 * n + 7) fun s' => HoldsTree n x i c s' ∧
      s'.nat "m" < n ∧ s'.natArray "d" (s'.nat "m") = 0 ∧ s'.realArray "l" (s'.nat "m") = 0 := by
  obtain ⟨hB, hi, ρ, T⟩ := hs
  refine ((findLeast_spec hB.size T.exists_outside).seq (T' := 5 * n + 4) ?_).mono (by omega)
    fun _ h => h
  rintro s₁ ⟨hm, hm0, hle⟩ hF₁
  have hd₁ := hF₁.natArray "d" (by decide)
  have hc₁ := hF₁.natArray "c" (by decide)
  have hw₁ := hF₁.natArray "w" (by decide)
  have hl₁ := hF₁.realArray "l" (by decide)
  have hu₁ := hF₁.realArray "u" (by decide)
  have hv₁ := hF₁.realArray "v" (by decide)
  have h1 : ∀ {j}, j ≤ n → s.natArray "d" j ≠ 0 → s.natArray "d" j = 1 := fun hj h =>
    (T.flag _ hj).resolve_left h
  have hB₁ := hB.frame hF₁ (by decide) (by decide) (by decide)
  have hi₁ := (hF₁.nat "i" (by decide)).trans hi
  have hspec := shiftPotentials_spec hB₁.size hi₁ rfl
    (by
      rw [hd₁, hc₁]
      exact fun j hj k hk hj0 _ => T.matching.inj j hj.le k hk.le hj.ne hk.ne
        (T.matched j hj (h1 hj.le hj0)))
    (by
      rw [hd₁, hc₁]
      intro j hj hj0
      have := T.matched j hj (h1 hj.le hj0)
      rcases T.matching.lt j hj.le hj.ne with h | h <;> omega)
  rw [hd₁, hc₁, hl₁, hu₁, hv₁] at hspec
  refine hspec.frame.mono le_rfl ?_
  rintro s₂ ⟨⟨g1, g2, g3, g4⟩, hF₂⟩
  have hm₂ := hF₂.nat "m" (by decide)
  have hd₂ := (hF₂.natArray "d" (by decide)).trans hd₁
  rw [hm₂, hd₂]
  refine ⟨⟨hB₁.frame hF₂ (by decide) (by decide) (by decide),
    (hF₂.nat _ (by decide)).trans hi₁, ρ, ?_⟩, hm, hm0, by rw [(g1 _ hm hm0).2, sub_self]⟩
  rw [hd₂, (hF₂.natArray "c" (by decide)).trans hc₁, (hF₂.natArray "w" (by decide)).trans hw₁]
  have hiff : ∀ r, (∃ k ≤ n, s.natArray "d" k = 1 ∧ s.natArray "c" k = r) ↔
      (r = i ∨ ∃ k < n, s.natArray "d" k ≠ 0 ∧ s.natArray "c" k = r) := fun r => by
    constructor
    · rintro ⟨k, hk, hk1, hkr⟩
      rcases hk.lt_or_eq with hk | rfl
      · exact .inr ⟨k, hk, by omega, hkr⟩
      · exact .inl (hkr.symm.trans T.root)
    · rintro (rfl | ⟨k, hk, hk0, hkr⟩)
      · exact ⟨n, le_rfl, T.root_mem, T.root⟩
      · exact ⟨k, hk.le, h1 hk.le hk0, hkr⟩
  exact T.update (T.slack_nonneg hm hm0) hle (fun r _ h => g3 r ((hiff r).1 h))
    (fun r _ h => g4 r fun h' => h ((hiff r).2 h'))
    (fun j hj h => g2 j hj (by omega)) (fun j hj h => (g1 j hj h).1) fun j hj h => (g1 j hj h).2

/-- An iteration adds a column to the tree, or finds a free column. -/
theorem searchStep_holds {c : ℕ} (hs : HoldsTree n x i c s) (hg : s.nat "g" = 0) :
    Within searchStep s (18 * n + 13) fun s' =>
      (s'.nat "g" = 0 ∧ HoldsTree n x i (c + 1) s') ∨ (s'.nat "g" = 1 ∧ HoldsPath n x i s') := by
  apply Within.of_wp
  rw [searchStep, wp_seq]
  refine (tighten_holds hs).wp (by omega) ?_
  rintro s₁ k₁ ⟨⟨hB, hi, ρ, T⟩, hm, hm0, hl0⟩ hF₁ hk₁
  have hg₁ : s₁.nat "g" = 0 := (hF₁.nat _ (by decide)).trans hg
  rw [wp_cond, wp_setNat]
  simp only [Test.Holds, NatExpr.eval, hB.size]
  refine ⟨by omega, fun hfree => ⟨by omega, .inr ⟨by simp, ⟨by simp [hB.size],
    by simp [hB.matrix], by simpa using hB.offset⟩, by simpa using T.feasible, ?_⟩⟩,
    fun hmat => ?_⟩
  · simp only [Memory.nat_setNat, Memory.natArray_setNat, Memory.realArray_setNat,
      String.reduceEq, ite_false]
    refine ⟨_, _, _, T.path hm hm0 hl0 hfree, ?_⟩
    rw [update_self]
    exact T.lt_size
  · have han : s₁.natArray "c" (s₁.nat "m") < n := by
      have := T.row_lt
      rcases T.matching.lt _ hm.le hm.ne with h | h <;> omega
    refine (growTree_spec hB rfl rfl han).wp (by omega) ?_
    rintro s₂ k₂ ⟨h1, h2, h3⟩ hF₂ -
    refine .inl ⟨(hF₂.nat _ (by decide)).trans hg₁, hB.frame hF₂ (by decide) (by decide)
      (by decide), (hF₂.nat _ (by decide)).trans hi, update ρ (s₁.nat "m") (c + 1), ?_⟩
    rw [h1, hF₂.natArray "c" (by decide), hF₂.realArray "u" (by decide),
      hF₂.realArray "v" (by decide)]
    exact T.add hm hm0 hl0 han h2 fun j hj h => h3 j hj (h.imp (fun h => by omega) id)

/-- The search for a free column, in at most `n` iterations. -/
theorem search_holds (hs : HoldsTree n x i 0 s) (hg : s.nat "g" = 0) :
    Within (.loop ("g" =ₙ 𝟎) searchStep) s ((18 * n + 14) * n + 1) (HoldsPath n x i) := by
  apply Within.of_wp
  refine wp_loop (fun s k => (s.nat "g" = 0 ∧ ∃ c, HoldsTree n x i c s ∧
    (18 * n + 14) * (n - c) + 1 ≤ k) ∨ (s.nat "g" = 1 ∧ HoldsPath n x i s ∧ 1 ≤ k))
    (.inl ⟨hg, 0, hs, by simp⟩) ?_
  rintro s k (⟨hg, c, hT, hk⟩ | ⟨hg, hP, hk⟩)
  · have hc : c < n := hT.2.2.elim fun _ T => T.lt_size
    obtain ⟨e, he⟩ : ∃ e, n - c = e + 1 := ⟨n - c - 1, by omega⟩
    have he' : n - (c + 1) = e := by omega
    rw [he, Nat.mul_succ] at hk
    refine ⟨by omega, fun _ => (searchStep_holds hT hg).wp (by omega) ?_,
      fun h => absurd (by simp [hg]) h⟩
    rintro s' k' (⟨hg', hT'⟩ | ⟨hg', hP'⟩) - hk'
    · exact .inl ⟨hg', c + 1, hT', by rw [he']; omega⟩
    · exact .inr ⟨hg', hP', by omega⟩
  · exact ⟨hk, fun h => by simp [hg] at h, fun _ => hP⟩

/-- The augmentation, in at most `n` iterations, since the numbers `ρ` decrease along the path. -/
theorem augment_holds (hs : HoldsPath n x i s) :
    Within augment s (3 * n + 1) (HoldsRows n x (i + 1)) := by
  obtain ⟨hB, hf, q, t, ρ, hP, hρ⟩ := hs
  apply Within.of_wp
  refine wp_loop (fun s' k => Base n x s' ∧ s'.realArray "u" = s.realArray "u" ∧
    s'.realArray "v" = s.realArray "v" ∧ s'.natArray "w" = s.natArray "w" ∧
    Path n (i + 1) (s'.nat "m") (entry n x) (s.realArray "u") (s.realArray "v") q
      (s.natArray "w") t ρ (s'.natArray "c") ∧ 3 * ρ (s'.nat "m") + 1 ≤ k)
    ⟨hB, rfl, rfl, rfl, hP, by omega⟩ ?_
  rintro s' k ⟨hB, hu, hv, hw, hP, hk⟩
  simp only [Test.Holds, NatExpr.eval, hB.size]
  refine ⟨by omega, fun hm => ?_, fun hm => ⟨hB, by rwa [hu, hv], ?_⟩⟩
  · have hlt := (hP.way _ hm hP.hole_mem).2.2.1
    simp only [wp_seq, wp_setNat, wp_setNatArray, NatExpr.eval, Memory.nat_setNat,
      Memory.nat_setNatArray, Memory.natArray_setNat, Memory.natArray_setNatArray,
      Memory.realArray_setNat, Memory.realArray_setNatArray, String.reduceEq, ite_true, ite_false,
      hw]
    refine ⟨by omega, by omega, ⟨by simp [hB.size], by simp [hB.matrix], ?_⟩, hu, hv, trivial,
      hP.step hm, by omega⟩
    simpa using hB.offset
  · have hmn : s'.nat "m" = n := le_antisymm hP.hole_le (not_lt.1 hm)
    rw [hu, hv]
    exact hmn ▸ hP.matching

/-- The insertion of a row. -/
theorem insertRow_holds (hs : HoldsRows n x i s) (hi : s.nat "i" = i) (hin : i < n) :
    Within insertRow s (18 * n * n + 23 * n + 8) (HoldsRows n x (i + 1)) := by
  have hT : (18 * n + 14) * n = 18 * n * n + 14 * n := Nat.add_mul ..
  apply Within.of_wp
  rw [insertRow, wp_seq]
  refine (startTree_holds hs hi hin).wp (by omega) fun s₁ k₁ h₁ _ hk₁ => ?_
  rw [wp_seq, wp_setNat]
  refine ⟨by omega, ?_⟩
  rw [wp_seq]
  refine (search_holds (i := i) (x := x) (n := n) ?_ (by simp)).wp (by omega)
    fun s₂ k₂ h₂ _ hk₂ => (augment_holds h₂).wp (by omega) fun _ _ h _ _ => h
  obtain ⟨hB, hi, hT⟩ := h₁
  exact ⟨⟨by simp [hB.size], by simp [hB.matrix], by simpa using hB.offset⟩, by simp [hi],
    by simpa using hT⟩

end External.PapadimitriouSteiglitz1982
