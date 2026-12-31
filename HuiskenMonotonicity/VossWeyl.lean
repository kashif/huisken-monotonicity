/-
Copyright (c) 2026 Kashif Rasul. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kashif Rasul
-/
module

public import HuiskenMonotonicity.Geometry.InducedRiemannianMetric
public import HuiskenMonotonicity.GaussFormula
public import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace
public import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartInverseGramDerivative

/-!
# The extrinsic divergence of a tangential field is the Voss-Weyl divergence

The tangential divergence of a vector field along an immersion is defined extrinsically,
`div_M X = g^{ij} ⟪D̄_{∂_i F} X, ∂_j F⟫`. For a tangential field `X = dF(Z)` it should agree
with the intrinsic divergence of `Z`, which in a chart is the Voss-Weyl formula

  `div Z = (1/√g) ∂_i (√g Z^i)`.

This is the Gauss-formula half of the divergence theorem for an immersed submanifold: the
divergence theorem says `∫ div_M X dμ = -∫ ⟪X, Hvec⟫ dμ`, and for the tangential part it
reduces to the intrinsic `∫ div Z dμ = 0`.

The library computes the right-hand side: `localDivergence` is the Voss-Weyl formula, and it
supplies Jacobi's formula in chart form, `∂_i √g = (∑_k Γ^k_{ik}) √g` with
`∑_k Γ^k_{ik} = ½ g^{kl} ∂_i g_{lk}`. `GaussFormula.lean` computes the left-hand side,
`div_M (∑ Z^k ∂_k F) = ∂_i Z^i + Z^k · ½ g^{ij} ∂_k g_{ij}`. The two meet because the
library's chart Gram matrix of the induced metric, read on the model space, is literally the
`frameGram` of the chart representation against the model basis.
-/

public section

open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

noncomputable section

namespace HuiskenMonotonicity

open Manifold DifferentialGeometry
  DifferentialGeometry.Geometry.Operator
  DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Chart
  (chartDensityOnE chartDensityOnE_contDiffOn chartDensity_pos)
open DifferentialGeometry.Analysis.Multilinear.Coordinates (chartModelBasis partialDeriv)
open DifferentialGeometry.Geometry.Metric.Coordinates (chartGramOnE)

universe u v w

variable {E₁ : Type u} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
variable {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E₁ H}
variable {M : Type v} [TopologicalSpace M] [ChartedSpace H M]
variable {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [IsManifold I ∞ M] [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E]

namespace SmoothImmersion

/-- On the chart target, the library's inverse chart Gram matrix is an inverse metric for the
model basis in the sense of `IsFrameInverse`. -/
theorem isFrameInverse_chartInvGramOnE [I.Boundaryless] (f : SmoothImmersion I M E) (α : M)
    {z : E₁} (hz : z ∈ (extChartAt I α).target) :
    IsFrameInverse (f.chartRep α) (chartModelBasis E₁) z
      (fun k l ↦ chartInvGramOnE f.inducedMetric α k l z) := by
  have hmem : (extChartAt I α).symm z ∈ (extChartAt I α).source :=
    (extChartAt I α).map_target hz
  have hbase : (extChartAt I α).symm z ∈ (trivializationAt E₁ (TangentSpace I) α).baseSet := by
    rw [trivializationAt_baseSet_eq_chartAt_source (I := I),
      ← extChartAt_source_eq_chartAt_source (I := I)]
    exact hmem
  have hmul := chartInvGramMatrix_mul_chartGramMatrix (I := I) f.inducedMetric α hbase
  intro i j
  have hentry := congrFun (congrFun hmul i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry
  rw [← hentry]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← f.chartGramOnE_inducedMetric α k j hz]
  rfl

/-- The library's partial derivative of a chart Gram entry is the Fréchet derivative of the
corresponding `frameGram` entry, since the two functions agree on the open chart target. -/
theorem partialDeriv_chartGramOnE [I.Boundaryless] (f : SmoothImmersion I M E) (α : M)
    {y : E₁} (hy : y ∈ (extChartAt I α).target)
    (i j k : Fin (Module.finrank ℝ E₁)) :
    partialDeriv k (chartGramOnE f.inducedMetric α i j) y =
      fderiv ℝ (fun z ↦ frameGram (f.chartRep α) (chartModelBasis E₁) z i j) y
        (chartModelBasis E₁ k) := by
  have hev : chartGramOnE f.inducedMetric α i j =ᶠ[nhds y]
      fun z ↦ frameGram (f.chartRep α) (chartModelBasis E₁) z i j := by
    filter_upwards [(isOpen_extChartAt_target (I := I) α).mem_nhds hy] with z hz
    exact f.chartGramOnE_inducedMetric α i j hz
  rw [partialDeriv, hev.fderiv_eq]

/-- **The Voss-Weyl divergence is the extrinsic tangential divergence.**

For coefficient functions `Z^i` on the chart, the Voss-Weyl formula
`(1/√g) ∂_i(√g Z^i)` for the induced metric equals the tangential divergence of the
tangential field `∑ Z^k ∂_k F` along the chart representation.

The left-hand side is the library's `localDivergence` written out; the right-hand side is the
extrinsic divergence of `TangentialCalculus.lean`. Both reduce to
`∂_i Z^i + Z^i · ½ g^{kl} ∂_i g_{kl}`: the left by the library's form of Jacobi's formula,
the right by the contracted Christoffel identity. -/
theorem vossWeyl_eq_tangentialDivergence [I.Boundaryless] (f : SmoothImmersion I M E) (α : M)
    {y : E₁} (hy : y ∈ (extChartAt I α).target)
    {Z : Fin (Module.finrank ℝ E₁) → E₁ → ℝ} (hZ : ∀ k, DifferentiableAt ℝ (Z k) y) :
    (∑ i, partialDeriv i (fun z ↦ Z i z * chartDensityOnE f.inducedMetric α z) y) /
        chartDensityOnE f.inducedMetric α y =
      tangentialDivergence (f.chartRep α)
        (tangentField (f.chartRep α) (chartModelBasis E₁) Z) (chartModelBasis E₁)
        (fun k l ↦ chartInvGramOnE f.inducedMetric α k l y) y := by
  set ρ := chartDensityOnE f.inducedMetric α with hρ
  have hopen := isOpen_extChartAt_target (I := I) α
  have hint : y ∈ interior (extChartAt I α).target := by rwa [hopen.interior_eq]
  have hρd : DifferentiableAt ℝ ρ y :=
    ((chartDensityOnE_contDiffOn (I := I) f.inducedMetric α).differentiableOn (by simp) y
      hy).differentiableAt (hopen.mem_nhds hy)
  have hρpos : 0 < ρ y := by
    have hbase : (extChartAt I α).symm y ∈ (trivializationAt E₁ (TangentSpace I) α).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source (I := I),
        ← extChartAt_source_eq_chartAt_source (I := I)]
      exact (extChartAt I α).map_target hy
    exact chartDensity_pos (I := I) f.inducedMetric α hbase
  -- the left-hand side, term by term: product rule, then Jacobi's formula
  have hterm : ∀ i, partialDeriv i (fun z ↦ Z i z * ρ z) y =
      (partialDeriv i (Z i) y + Z i y * ((1 / 2 : ℝ) * ∑ k, ∑ l,
        chartInvGramOnE f.inducedMetric α k l y *
          partialDeriv i (chartGramOnE f.inducedMetric α l k) y)) * ρ y := by
    intro i
    have hmul : fderiv ℝ (fun z ↦ Z i z * ρ z) y =
        Z i y • fderiv ℝ ρ y + ρ y • fderiv ℝ (Z i) y := fderiv_mul (hZ i) hρd
    have hjac := partialDeriv_chartDensityOnE_eq_sum_chartChristoffel_diag (I := I)
      f.inducedMetric α i hint
    rw [sum_chartChristoffel_diag_eq_half_trace (I := I) f.inducedMetric α i y] at hjac
    rw [partialDeriv, hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [show fderiv ℝ ρ y (chartModelBasis E₁ i) = partialDeriv i ρ y from rfl, hjac]
    simp only [partialDeriv]
    ring
  have hlhs : (∑ i, partialDeriv i (fun z ↦ Z i z * ρ z) y) / ρ y =
      ∑ i, (partialDeriv i (Z i) y + Z i y * ((1 / 2 : ℝ) * ∑ k, ∑ l,
        chartInvGramOnE f.inducedMetric α k l y *
          partialDeriv i (chartGramOnE f.inducedMetric α l k) y)) := by
    simp only [hterm, ← Finset.sum_mul]
    rw [mul_div_cancel_right₀ _ hρpos.ne']
  rw [hlhs, tangentialDivergence_tangentField (f.contDiffAt_chartRep α hy)
    (chartModelBasis E₁) (f.isFrameInverse_chartInvGramOnE α hy)
    (fun i j ↦ chartInvGramOnE_symm (I := I) f.inducedMetric α i j y) hZ,
    Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- match the library's chart quantities to the frame quantities, then relabel
  have hS : ∑ k, ∑ l, chartInvGramOnE f.inducedMetric α k l y *
        partialDeriv i (chartGramOnE f.inducedMetric α l k) y =
      ∑ k, ∑ l, chartInvGramOnE f.inducedMetric α k l y *
        fderiv ℝ (fun z ↦ frameGram (f.chartRep α) (chartModelBasis E₁) z k l) y
          (chartModelBasis E₁ i) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [f.partialDeriv_chartGramOnE α hy, fderiv_frameGram_comm]
  rw [hS]
  ring

/-- **Beltrami's formula for `|F|²/2` in a chart.** With the library's inverse chart Gram
matrix as the inverse metric, the tangential divergence of the tangential part of the
position vector is `n + ⟪F, Hvec⟫`. -/
theorem tangentialDivergence_tangentialPart_chartRep [I.Boundaryless]
    (f : SmoothImmersion I M E) (α : M) {y : E₁}
    (hy : y ∈ (extChartAt I α).target) :
    tangentialDivergence (f.chartRep α)
        (fun z ↦ tangentialPart (f.chartRep α) (chartModelBasis E₁)
          (fun k l ↦ chartInvGramOnE f.inducedMetric α k l z) z (f.chartRep α z))
        (chartModelBasis E₁) (fun k l ↦ chartInvGramOnE f.inducedMetric α k l y) y =
      (Module.finrank ℝ E₁ : ℝ) + ⟪f.chartRep α y, meanCurvatureNormal (f.chartRep α)
          (chartModelBasis E₁) (fun k l ↦ chartInvGramOnE f.inducedMetric α k l y) y⟫_ℝ := by
  have hopen := isOpen_extChartAt_target (I := I) α
  have h := tangentialDivergence_tangentialPart_position (f.contDiffAt_chartRep α hy)
    (chartModelBasis E₁) (chartModelBasis E₁).span_eq
    (fun z k l ↦ chartInvGramOnE f.inducedMetric α k l z)
    (by filter_upwards [hopen.mem_nhds hy] with z hz
        exact f.isFrameInverse_chartInvGramOnE α hz)
    (fun z i j ↦ chartInvGramOnE_symm (I := I) f.inducedMetric α i j z)
    (fun k l ↦ ((chartInvGramOnE_contDiffOn (I := I) f.inducedMetric α k l).contDiffAt
      (hopen.mem_nhds hy)).differentiableAt (by simp))
  simpa using h

end SmoothImmersion

end HuiskenMonotonicity
