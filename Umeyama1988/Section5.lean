module

public import Umeyama1988.Section2
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Section V: the simulation experiments

The two mathematical claims of the section: the expected value (58) of the criterion when the weights
are perturbed by a uniformly distributed noise, and the end of the hill-climbing method. -/

@[expose] public section

namespace Umeyama1988

open Matrix MeasureTheory ProbabilityTheory

variable {n : ℕ}

/-- The variance of the uniform distribution on `[-ε, ε]` is `ε² / 3`. -/
theorem integral_sq_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {ε : ℝ} (hε : 0 < ε)
    {X : Ω → ℝ} (hX : pdf.IsUniform X (Set.Icc (-ε) ε) μ volume) :
    Integrable (fun ω => X ω ^ 2) μ ∧ ∫ ω, X ω ^ 2 ∂μ = ε ^ 2 / 3 := by
  have hvol : volume (Set.Icc (-ε) ε) = ENNReal.ofReal (2 * ε) := by
    rw [Real.volume_Icc]; ring_nf
  have h0 : volume (Set.Icc (-ε) ε) ≠ 0 := by
    rw [hvol]; simpa using hε
  have hm : AEMeasurable X μ := hX.aemeasurable
  have hmap : μ.map X = (volume (Set.Icc (-ε) ε))⁻¹ • volume.restrict (Set.Icc (-ε) ε) :=
    hX.map_eq
  have hsq : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (μ.map X) :=
    (continuous_pow 2).aestronglyMeasurable
  constructor
  · refine (integrable_map_measure hsq hm).1 ?_
    rw [hmap]
    exact ((continuous_pow 2).integrableOn_Icc ).smul_measure (ENNReal.inv_ne_top.2 h0)
  · rw [← integral_map (f := fun x : ℝ => x ^ 2) hm hsq, hmap, integral_smul_measure,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith), integral_pow,
      hvol, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
    simp only [smul_eq_mul]
    field_simp
    norm_num
    ring

/-- **Equation (58)** (`eq:58`): let `H` be obtained from `G` by adding to each weight of an arc a noise
that is uniformly distributed in `[-ε, ε]`, and by a shuffle `Φ` of the nodes. The expected value of
the criterion of `Φ` is `ε² n (n - 1) / 3`, and so is that of the least criterion if `Φ` is almost surely
optimum. The noises need not be independent (for undirected graphs those of `(i, j)` and `(j, i)` are
equal). The statement is about matrices, since the noise can make weights negative. -/
theorem equation58 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ε : ℝ}
    (hε : 0 < ε) (A : Matrix (Fin n) (Fin n) ℝ) {N : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hdiag : ∀ ω i, N ω i i = 0)
    (hN : ∀ i j, i ≠ j → pdf.IsUniform (fun ω => N ω i j) (Set.Icc (-ε) ε) μ volume)
    (Φ : Equiv.Perm (Fin n)) {B : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ ω i j, B ω (Φ i) (Φ j) = A i j + N ω i j) :
    ∫ ω, matrixCriterion A (B ω) Φ ∂μ = ε ^ 2 * n * (n - 1) / 3 ∧
      ((∀ᵐ ω ∂μ, ∀ Ψ, matrixCriterion A (B ω) Φ ≤ matrixCriterion A (B ω) Ψ) →
        ∫ ω, ⨅ Ψ, matrixCriterion A (B ω) Ψ ∂μ = ε ^ 2 * n * (n - 1) / 3) := by
  have h1 : ∫ ω, matrixCriterion A (B ω) Φ ∂μ = ε ^ 2 * n * (n - 1) / 3 := by
    have h2 : ∀ ω, matrixCriterion A (B ω) Φ = ∑ i, ∑ j ∈ Finset.univ.erase i, N ω i j ^ 2 :=
      fun ω => by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp [hB, hdiag]
    simp only [h2]
    have h3 : ∀ i, ∀ j ∈ Finset.univ.erase i, Integrable (fun ω => N ω i j ^ 2) μ ∧
        ∫ ω, N ω i j ^ 2 ∂μ = ε ^ 2 / 3 := fun i j hj =>
      integral_sq_of_isUniform hε (hN i j (Finset.ne_of_mem_erase hj).symm)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj => (h3 i j hj).1]
    have h4 : ∀ i : Fin n, ∫ ω, ∑ j ∈ Finset.univ.erase i, N ω i j ^ 2 ∂μ =
        ((n : ℝ) - 1) * (ε ^ 2 / 3) := fun i => by
      rw [integral_finsetSum _ fun j hj => (h3 i j hj).1,
        Finset.sum_congr rfl fun j hj => (h3 i j hj).2]
      have hn : 1 ≤ n := i.pos
      simp [Finset.card_erase_of_mem, Nat.cast_sub hn]
    rw [Finset.sum_congr rfl fun i _ => h4 i]
    simp
    ring
  refine ⟨h1, fun hopt => ?_⟩
  rw [← h1]
  refine integral_congr_ae (hopt.mono fun ω hω => ?_)
  exact le_antisymm (ciInf_le (Finite.bddBelow_range _) Φ) (le_ciInf hω)

/-- A step of the hill-climbing method: the exchange of the correspondents of two nodes decreases the
criterion. -/
def Improves (G H : WeightedGraph n) (Φ Ψ : Equiv.Perm (Fin n)) : Prop :=
  (∃ i j, Ψ = Φ * Equiv.swap i j) ∧ criterion G H Ψ < criterion G H Φ

/-- **Hill climbing** (`sec5:hill-climbing`): the method, which exchanges the correspondents of two
nodes as long as this decreases the criterion, ends. Started at any matching, for example at the one
that the eigendecompositions give, it reaches a matching that no exchange improves, whose criterion
is not larger. -/
theorem hill_climbing (G H : WeightedGraph n) :
    WellFounded (fun Ψ Φ => Improves G H Φ Ψ) ∧
      ∀ Φ, ∃ Ψ, Relation.ReflTransGen (Improves G H) Φ Ψ ∧ criterion G H Ψ ≤ criterion G H Φ ∧
        ∀ i j, criterion G H Ψ ≤ criterion G H (Ψ * Equiv.swap i j) := by
  have hwf : WellFounded (fun Ψ Φ : Equiv.Perm (Fin n) => Improves G H Φ Ψ) := by
    have h := (Finite.wellFounded_of_trans_of_irrefl
      fun Ψ Φ : Equiv.Perm (Fin n) => criterion G H Ψ < criterion G H Φ)
    exact Subrelation.wf (fun h => h.2) h
  refine ⟨hwf, fun Φ => hwf.induction (C := fun Φ => ∃ Ψ, Relation.ReflTransGen (Improves G H) Φ Ψ ∧
    criterion G H Ψ ≤ criterion G H Φ ∧
      ∀ i j, criterion G H Ψ ≤ criterion G H (Ψ * Equiv.swap i j)) Φ fun Φ ih => ?_⟩
  by_cases h : ∃ i j, criterion G H (Φ * Equiv.swap i j) < criterion G H Φ
  · obtain ⟨i, j, hij⟩ := h
    obtain ⟨Ψ, h1, h2, h3⟩ := ih (Φ * Equiv.swap i j) ⟨⟨i, j, rfl⟩, hij⟩
    exact ⟨Ψ, h1.head ⟨⟨i, j, rfl⟩, hij⟩, h2.trans hij.le, h3⟩
  · push Not at h
    exact ⟨Φ, Relation.ReflTransGen.refl, le_rfl, h⟩

end Umeyama1988
