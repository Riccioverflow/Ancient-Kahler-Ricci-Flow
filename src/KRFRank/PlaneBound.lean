import KRFRank.PlaneVariation
import KRFRank.PairTransport
import DifferentialGeometry.Geometry.Metric.Tensor.CompactBounds

/-! # A homogeneous differential estimate for each sectional curvature -/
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
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}


variable {e : Fin 4 → TangentSpace I x}

open FiberMetric Tensor0S.Coordinates

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem dRic_unit_bound {w : TangentSpace I x} (hw : g.inner x w w = 1)
    (u : TangentSpace I x) :
    |dRic g x u w w| ≤
      Real.sqrt (normSq0S g x 3 (metricNabla0S g (metricRicci g) x)) *
        Real.sqrt (g.inner x u u) := by
  have h := abs_apply_le_sqrt_normSq_mul_prod g x 3 (metricNabla0S g (metricRicci g) x)
    (vec3 u w w)
  rw [Fin.prod_univ_three] at h
  change |dRic g x u w w| ≤ _ * (Real.sqrt (g.inner x u u) * Real.sqrt (g.inner x w w) *
    Real.sqrt (g.inner x w w)) at h
  rwa [hw,Real.sqrt_one,mul_one,mul_one] at h

theorem ProductAt.section_variation_bound (he : ProductAt g J x e)
    (hd : Module.finrank ℝ E = 4) (hm : VanishingMixed g x e) {α : ℝ} (ha : 0 < α)
    (hl : ∀ z : TangentSpace I x, α * g.inner x z z ≤ ricciTensor g x z z)
    (w a b : TangentSpace I x) :
    |-dRm g x w a b a b| ≤
      (Real.sqrt (normSq0S g x 3 (metricNabla0S g (metricRicci g) x)) *
        Real.sqrt (g.inner x w w) / α) * |paperRm g x a b a b| := by
  let K := Real.sqrt (normSq0S g x 3 (metricNabla0S g (metricRicci g) x)) *
    Real.sqrt (g.inner x w w) / α
  have hK : 0 ≤ K := by unfold K; positivity
  have h₀ : α ≤ hol g J x (e 0) := by
    simpa [he.ricci_diag hd,part,he.orth] using hl (e 0)
  have h₂ : α ≤ hol g J x (e 2) := by
    simpa [he.ricci_diag hd,part,he.orth] using hl (e 2)
  have hc (i) (hi : α ≤ hol g J x (e i)) (c : ℝ) :
      |c*c*dRic g x w (e i) (e i)| ≤ K * (c*c*hol g J x (e i)) := by
    have h := dRic_unit_bound (show g.inner x (e i) (e i) = 1 by simp [he.orth]) w
    have hh : |dRic g x w (e i) (e i)| ≤ K*α := by
      unfold K
      rwa [div_mul_cancel₀ _ ha.ne']
    rw [abs_mul,abs_of_nonneg (mul_self_nonneg c),mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hi hK)) (mul_self_nonneg c)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) hK)
  rw [hm.formula he.toAdapted hd,he.formula,mul_add K]
  exact (abs_add_le _ _).trans (add_le_add (hc 0 h₀ _) (hc 2 h₂ _))

end AncientKRF.TwoPlanes
end
