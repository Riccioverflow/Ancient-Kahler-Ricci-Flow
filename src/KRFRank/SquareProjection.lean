import KRFRank.SquareHessian
import KRFRank.WeightCount
import KRFRank.AllWeightProjection
import KRFRank.MinimumComparison

/-! # Transverse positivity of the squared gradient at a critical point -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.Soliton
open Symmetry TwoPlanes DifferentialGeometry.Geometry.Operator
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {p : M}

local notation "I₁" => 𝓘(ℝ,E)
open DifferentialGeometry.Geometry.Geodesic.Equation
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "Rk" => Module.finrank ℝ E
open DifferentialGeometry.Analysis.ODE
variable {σ a : ℝ}


open EntropyRigidity Newton


theorem square_critical (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) :
    Newton.gradNormSq g f p = 0 ∧ gradFun g (Newton.gradNormSq g f) p = 0 := by
  constructor
  · change g.inner p (gradFun g f p) (gradFun g f p) = 0
    rw [hp,map_zero]
  change gradG g (Newton.gradNormSq g f) p = 0
  rw [gradient_square_field hs]
  change ((2:ℝ) • shift g) p (gradFun g f p) = 0
  rw [hp,map_zero]

theorem square_projector (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) :
    ∃ P : E →L[ℝ] E, (∀ u, P (P u) = P u) ∧ (∀ u, Weight g p (P u) 0) ∧
      ∀ v : E, P v = 0 → v ≠ 0 → 0 < hessFun g (Newton.gradNormSq g f) p v v := by
  let W := weightSpace g p 0
  obtain ⟨P,hP⟩ := exists_projector g W
  let L : E →ₗ[ℝ] E := P
  refine ⟨L.toContinuousLinearMap,fun u => ?_,fun u => (hP u).1,fun v hv hv' => ?_⟩
  · change P (P u) = P u
    by_contra he
    have ha := g.pos p _ (sub_ne_zero.mpr he)
    rw [map_sub (g.inner p),sub_apply,(hP (P u)).2 _ (W.sub_mem (hP _).1 (hP _).1),sub_self] at ha
    exact lt_irrefl _ ha
  rw [square_hess_critical hs hp]
  refine mul_pos two_pos (g.pos _ _ ?_)
  intro h
  have hw : (v : TangentSpace I₁ p) ∈ W := by
    have aux (w : TangentSpace I₁ p) (hw : shift g p w = 0) : Weight g p w 0 := by
      change (1/2:ℝ) • w - ricciSharp g p w = 0 at hw
      rw [Weight,sub_zero]
      exact (sub_eq_zero.mp hw).symm
    exact aux v h
  have hh := (hP v).2 v hw
  change P v = 0 at hv
  rw [hv,map_zero,zero_apply] at hh
  exact (g.pos p v hv').ne hh

end AncientKRF.Soliton
end
