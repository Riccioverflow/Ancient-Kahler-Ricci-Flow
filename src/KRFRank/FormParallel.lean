import KRFRank.FormReaction
import KRFRank.HeatGreen
import DifferentialGeometry.Geometry.Operator.WeightedLaplacianTensorNorm

/-! # Parallelism of Hermitian forms with constant trace on a compact Kähler manifold -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
local notation "Fn" => C^∞⟮I,M;ℝ⟯


variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {c d : ℝ}

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {ρ : Fin (Module.finrank ℝ E) → ℝ}

open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open EntropyRigidity
attribute [local instance] primitiveMeas primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
variable [CompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [BoundarylessManifold I M] in
theorem FormClosed.norm_identity (h : FormClosed g J B) (hk : IsKahler g J)
    (hc : RiemannianMetricComplete g)
    (hs : ∀ a b, B x (vec2 a b) = B x (vec2 b a))
    (hj : ∀ a b, B x (vec2 (J x a) (J x b)) = B x (vec2 a b))
    (ht : ∀ y, metricTracePair0SAt g (B y) = c)
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    (hr : ∀ i z, B x (vec2 (e i) z) = ρ i * g.inner x (e i) z) :
    ΔG g (⟨fun y => normSq0S g y 2 (B y), normSq0S_smooth g B⟩ : Fn) x =
      (∑ i, ∑ j, (ρ i - ρ j)^2 * bisec (paperRm g x) (J x) (e i) (e j)) +
        2 * normSq0S g x 3 (metricNabla0S g B x) := by
  rw [← h.rough_identity hk hc hs hj ht he hr]
  exact laplacian_normSq0S_eq g B x

omit [BoundarylessManifold I M] in
theorem FormClosed.parallel (h : FormClosed g J B) (hk : IsKahler g J)
    (hb : ∀ x, BKAt g J x)
    (hs : ∀ x a b, B x (vec2 a b) = B x (vec2 b a))
    (hj : ∀ x a b, B x (vec2 (J x a) (J x b)) = B x (vec2 a b))
    (ht : ∀ y, metricTracePair0SAt g (B y) = c) :
    ∀ x, metricNabla0S g B x = 0 := by
  have hc : RiemannianMetricComplete g := by constructor; infer_instance
  let f : Fn := ⟨fun y => normSq0S g y 2 (B y),normSq0S_smooth g B⟩
  have hh (x) : 2 * normSq0S g x 3 (metricNabla0S g B x) ≤ ΔG g f x := by
    obtain ⟨b,r,he,hr⟩ := form_spectrum g (hs x)
    unfold f
    rw [h.norm_identity hk hc (hs x) (hj x) ht he hr]
    apply le_add_of_nonneg_left
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (sq_nonneg _) ((complexBK_iff (hk.identities x)).mp (hb x) _ _)
  let : (μg g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
  have hz : (∫ x, ΔG g f x ∂μg g) = 0 := delta_zero g f.contMDiff
  have hn : ∀ x, 0 ≤ ΔG g f x := fun x =>
    (mul_nonneg (by norm_num) (normSq0S_nonneg _ _ _ _)).trans (hh x)
  have he := DifferentialGeometry.Analysis.eq_zero_of_integral_eq_zero_of_continuous_nonneg
    (μg g) (Δ_g_contMDiff g f).continuous hn (delta_int g f.contMDiff) hz
  intro x
  apply (normSq0S_eq_zero_iff _ _ _ _).mp
  have hle := (hh x).trans_eq (show ΔG g f x = 0 from congrFun he x)
  exact le_antisymm (nonpos_of_mul_nonpos_right hle (by norm_num)) (normSq0S_nonneg _ _ _ _)

end AncientKRF.TwoPlanes
end
