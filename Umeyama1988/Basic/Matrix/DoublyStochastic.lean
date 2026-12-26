module

public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Analysis.Convex.Birkhoff
public import Mathlib.Basic.Real.Basic

/-! # Linear functions on doubly stochastic matrices

A linear function on the doubly stochastic matrices is at least its least value on the permutation
matrices, by Birkhoff's theorem, and it attains that value at the identity only when the identity is
the only permutation matrix that attains it. -/

@[expose] public section

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : Matrix ι ι ℝ} {c : ι → ι → ℝ} {m : ℝ}

/-- The value of the linear function with coefficients `c` at a doubly stochastic matrix is an average
of its values at the permutation matrices. -/
theorem exists_sum_mul_eq_of_mem_doublyStochastic (hD : D ∈ doublyStochastic ℝ ι) (c : ι → ι → ℝ) :
    ∃ w : Equiv.Perm ι → ℝ, (∀ σ, 0 ≤ w σ) ∧ ∑ σ, w σ = 1 ∧
      (∀ i j, D i j = ∑ σ, w σ * if σ i = j then 1 else 0) ∧
      ∑ i, ∑ j, D i j * c i j = ∑ σ, w σ * ∑ i, c i (σ i) := by
  obtain ⟨w, hw, hw1, hD'⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hD
  have hentry : ∀ i j, D i j = ∑ σ, w σ * if σ i = j then 1 else 0 := by
    intro i j
    rw [← hD']
    simp [Matrix.sum_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, eq_comm]
  refine ⟨w, hw, hw1, hentry, ?_⟩
  simp_rw [hentry, Finset.sum_mul, Finset.mul_sum]
  have : ∀ i, ∑ j, ∑ σ, w σ * (if σ i = j then 1 else 0) * c i j = ∑ σ, w σ * c i (σ i) := by
    intro i
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [mul_assoc]
  simp_rw [this]
  exact Finset.sum_comm

theorem le_sum_mul_of_mem_doublyStochastic (hD : D ∈ doublyStochastic ℝ ι)
    (h : ∀ σ : Equiv.Perm ι, m ≤ ∑ i, c i (σ i)) : m ≤ ∑ i, ∑ j, D i j * c i j := by
  obtain ⟨w, hw, hw1, -, hc⟩ := exists_sum_mul_eq_of_mem_doublyStochastic hD c
  rw [hc]
  calc m = ∑ σ, w σ * m := by rw [← Finset.sum_mul, hw1, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (h σ) (hw σ)

theorem eq_one_of_sum_mul_le_of_mem_doublyStochastic (hD : D ∈ doublyStochastic ℝ ι)
    (h : ∀ σ : Equiv.Perm ι, σ ≠ 1 → m < ∑ i, c i (σ i)) (h1 : m ≤ ∑ i, c i i)
    (hm : ∑ i, ∑ j, D i j * c i j ≤ m) : D = 1 := by
  obtain ⟨w, hw, hw1, hentry, hc⟩ := exists_sum_mul_eq_of_mem_doublyStochastic hD c
  have hle : ∀ σ, w σ * m ≤ w σ * ∑ i, c i (σ i) := fun σ =>
    mul_le_mul_of_nonneg_left
      (by rcases eq_or_ne σ 1 with rfl | hσ
          · simpa using h1
          · exact (h σ hσ).le) (hw σ)
  have hsum : ∑ σ, w σ * m = m := by rw [← Finset.sum_mul, hw1, one_mul]
  have hzero : ∀ σ, σ ≠ 1 → w σ = 0 := by
    intro σ hσ
    by_contra hne
    have hpos : 0 < w σ := lt_of_le_of_ne (hw σ) (Ne.symm hne)
    have := Finset.sum_lt_sum (s := Finset.univ) (fun σ _ => hle σ)
      ⟨σ, Finset.mem_univ σ, mul_lt_mul_of_pos_left (h σ hσ) hpos⟩
    rw [hsum, ← hc] at this
    exact absurd hm (not_le.2 this)
  have hone : w 1 = 1 := by
    rw [← hw1, Finset.sum_eq_single 1 (fun σ _ hσ => hzero σ hσ) (by simp)]
  ext i j
  rw [hentry, Finset.sum_eq_single 1 (fun σ _ hσ => by rw [hzero σ hσ, zero_mul]) (by simp), hone]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

end Matrix

/-- For two strictly decreasing sequences, `∑ᵢ (βᵢ - α_{σ(i)})²` is least when `σ` is the identity. -/
theorem sum_sub_sq_le_comp_perm {ι : Type*} [Fintype ι] [LinearOrder ι] {α β : ι → ℝ}
    (hα : Antitone α) (hβ : Antitone β) (σ : Equiv.Perm ι) :
    ∑ i, (α i - β i) ^ 2 ≤ ∑ i, (α (σ i) - β i) ^ 2 := by
  have hm : Monovary β α := hβ.monovary hα
  have h := hm.sum_mul_comp_perm_le_sum_mul (σ := σ)
  have h2 : ∑ i, α (σ i) ^ 2 = ∑ i, α i ^ 2 := Equiv.sum_comp σ fun i => α i ^ 2
  have e1 : ∑ i, (α i - β i) ^ 2 = ∑ i, α i ^ 2 + ∑ i, β i ^ 2 - 2 * ∑ i, β i * α i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (α (σ i) - β i) ^ 2 =
      ∑ i, α (σ i) ^ 2 + ∑ i, β i ^ 2 - 2 * ∑ i, β i * α (σ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2, h2]
  linarith

theorem sum_sub_sq_lt_comp_perm {n : ℕ} {α β : Fin n → ℝ} (hα : StrictAnti α) (hβ : StrictAnti β)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    ∑ i, (α i - β i) ^ 2 < ∑ i, (α (σ i) - β i) ^ 2 := by
  have hm : Monovary β α := hβ.antitone.monovary hα.antitone
  refine lt_of_le_of_ne (sum_sub_sq_le_comp_perm hα.antitone hβ.antitone σ) fun heq => hσ ?_
  have h2 : ∑ i, α (σ i) ^ 2 = ∑ i, α i ^ 2 := Equiv.sum_comp σ fun i => α i ^ 2
  have e : ∑ i, β i * α (σ i) = ∑ i, β i * α i := by
    have e1 : ∑ i, (α i - β i) ^ 2 = ∑ i, α i ^ 2 + ∑ i, β i ^ 2 - 2 * ∑ i, β i * α i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, (α (σ i) - β i) ^ 2 =
        ∑ i, α (σ i) ^ 2 + ∑ i, β i ^ 2 - 2 * ∑ i, β i * α (σ i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, h2] at heq
    linarith
  have hmono := (hm.sum_mul_comp_perm_eq_sum_mul_iff (σ := σ)).1 e
  have hσm : StrictMono σ := by
    intro i j hij
    by_contra hle
    have hlt : σ j < σ i := lt_of_le_of_ne (not_lt.1 hle) fun h => hij.ne' (σ.injective h)
    have := hmono (i := i) (j := j) (hα hlt)
    exact absurd this (not_le.2 (hβ hij))
  ext i
  have := congrFun (Subsingleton.elim (hσm.orderIsoOfSurjective σ σ.surjective) (OrderIso.refl _) ▸ rfl :
    (hσm.orderIsoOfSurjective σ σ.surjective : Fin n → Fin n) = OrderIso.refl (Fin n)) i
  simpa using congrArg Fin.val this
