import KRFRank.RicciNormTime
import KRFRank.RicciSpectrum
import KRFRank.DensityJet
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Drift

/-! # Local conservation law for the squared Ricci form on Kähler surfaces -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1000000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open Set Filter
open scoped Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f : Module.Basis ι ℝ (TangentSpace I x)} {r : ι → ℝ}

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
variable [SigmaCompactSpace M] {F : AncientFlow I M} {t : ℝ}

omit [SigmaCompactSpace M] in
theorem density_paired (hk : IsKahler g J) (hb : BKAt g J x)
    (hd : Module.finrank ℝ E = 4) :
    ∃ a c : ℝ, metricScalarAt g x = 2 * (a+c) ∧
      normSq0S g x 2 (metricRicciAt g x) = 2 * (a^2+c^2) ∧
      density g x = 8 * a * c ∧ 0 ≤ c ∧ c ≤ a := by
  obtain ⟨b,a,c,hf,hr,hs,hle⟩ := ricci_paired hk hb hd
  have hn := ricci_diagonal_norm (f := b) (r := fun i => if i.val < 2 then a else c) hf hr
  norm_num [Fin.sum_univ_four] at hn
  refine ⟨a,c,hs,by rw [normSq0S,hn]; ring,by rw [density,hs,normSq0S,hn]; ring,?_,hle⟩
  have hc := ricci_nonneg hk x hb (b 2)
  rw [metricRicciAt_apply_eq_ricciTensor,hr] at hc
  norm_num at hc
  exact hc

theorem density_time (ht : t < 0) (hk : IsKahler (F.S.metric t) J)
    (hb : BKAt (F.S.metric t) J x) (hd : Module.finrank ℝ E = 4) :
    HasDerivAt (fun s => productDensity F s x)
      (F.S.scalar t x * productDensity F t x +
        2 * F.S.scalar t x * Family.laplacianAt (flowG F.S) t (F.S.scalar t) x -
        4 * ricciHessian (F.S.metric t) x) t := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨b,a,c,hf,hr,hs,_⟩ := ricci_paired hk hb hd
  let r := fun i : Fin 4 => if i.val < 2 then a else c
  have hn : ricciNorm F.S t x = ∑ i, r i ^ 2 := ricci_diagonal_norm (f := b) hf hr
  have h₂ : ricciNorm F.S t x = 2 * (a^2+c^2) := by
    rw [hn]; norm_num [r,Fin.sum_univ_four]; ring
  have h₃ : ∑ i, r i ^ 3 = 2 * (a^3+c^3) := by
    norm_num [r,Fin.sum_univ_four]; ring
  have hR : F.S.scalar t x = 2 * (a+c) := hs
  have h₁ : HasDerivAt (fun s => F.S.scalar s x)
      (Family.laplacianAt (flowG F.S) t (F.S.scalar t) x + 2 * ricciNorm F.S t x) t :=
    (scalar_curvature_evolution F.S F.onPast ⟨t,ht⟩ x).hasDerivAt (Iic_mem_nhds ht)
  have h₄ := ricci_norm_time (F := F) (f := b) (r := r) ht hk hb hf hr
  have he : productDensity F t x = (F.S.scalar t x)^2 - 2 * ricciNorm F.S t x := rfl
  apply ((h₁.pow 2).sub (h₄.const_mul 2)).congr_deriv
  rw [he,hR,h₂,h₃]
  ring

variable [IsManifold I 1 M]

theorem density_time_div (ht : t < 0) (hk : IsKahler (F.S.metric t) J)
    (hb : BKAt (F.S.metric t) J x) (hd : Module.finrank ℝ E = 4) :
    HasDerivAt (fun s => productDensity F s x)
      (F.S.scalar t x * productDensity F t x - 4 * divergenceG (F.S.metric t)
        (ricDriftVec (F.S.metric t) (metricScalar_smooth (F.S.metric t))) x) t := by
  apply (density_time (F := F) ht hk hb hd).congr_deriv
  have h : ContMDiff I 𝓘(ℝ,ℝ) ∞ (F.S.scalar t) := metricScalar_smooth (F.S.metric t)
  rw [laplacianAt_eq_delta (flowG F.S) t h rfl,ricDriftDiv]
  change F.S.scalar t x * productDensity F t x +
      2 * F.S.scalar t x * ΔG (F.S.metric t) ⟨_,h⟩ x -
      4 * ricciHessian (F.S.metric t) x =
    F.S.scalar t x * productDensity F t x - 4 * (ricciHessian (F.S.metric t) x -
      1/2 * F.S.scalar t x * ΔG (F.S.metric t) ⟨_,h⟩ x)
  ring

end AncientKRF.TwoPlanes
end
