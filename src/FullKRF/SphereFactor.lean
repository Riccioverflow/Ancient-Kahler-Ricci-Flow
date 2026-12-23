import FullKRF.SphereRadial
import FullKRF.SphereRigidity
import FullKRF.RealFactorDiameter

/-! # A normalized compact symmetric Einstein factor homeomorphic to a sphere has positive space form curvature -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open CurvatureTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Operator
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace
local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

set_option maxHeartbeats 3500000 in
theorem RealFactor.sphere_curvature (N : RealFactor.{u} n) (hn : 2 ≤ n)
    (e : N.X ≃ₜ Smith.StdSphere n) (p : N.X) :
    ∃ k : ℝ, 0 < k ∧ ∀ a b c : TangentSpace I₁ p, operator N.g p a b c =
      k • (N.g.inner p b c • a - N.g.inner p a c • b) := by
  let : NeZero (Module.finrank ℝ En) := ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let : IsManifold I₁ 1 N.X := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace N.X := Manifold.metrizableSpace I₁ N.X
  let : T3Space N.X := inferInstance
  let : RiemannianBundle (fun x : N.X => TangentSpace I₁ x) := ⟨N.g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle En (fun x : N.X => TangentSpace I₁ x) :=
    ⟨⟨N.g.inner,N.g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace N.X := EMetricSpace.ofRiemannianMetric I₁ N.X
  let : MetricSpace N.X := HopfRinow.riemMetricSpace (I := I₁) (M := N.X)
  let : IsRiemannianManifold I₁ N.X := ⟨fun _ _ => rfl⟩
  have hE : IsMetricNorm N.g := fun x w => tensor0SBundle_enorm_eq_riemannianBundle_enorm N.g x w
  obtain ⟨q,s,R,B,h⟩ := RoundSphere.pole N.g hE N.symm e p
  obtain ⟨v,hv,hl⟩ := Conjugacy.Motion.minimizing_vector N.g hE p q
  have hr : RealPropagation.RicNonneg N.g p := by
    intro w
    rw [metricRicciAt_apply_eq_ricciTensor,N.einstein]
    exact mul_nonneg (by norm_num) (metric_inner_self_nonneg _ _ _)
  have hp : 0 < N.g.inner p v v := Real.sqrt_pos.mp ((dist_pos.mpr h.other.symm).trans_eq hl.symm)
  have ht : ricciTensor N.g p v v ≤ ((n:ℝ)-1)*Real.pi^2 := by
    have hn' : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n from hn)
    have hd := N.diameter p q
    rw [show riemannianEDistOf N.g p q = ENNReal.ofReal (dist p q) from edist_dist p q] at hd
    have hx := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hd
    rw [← hl] at hx
    have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
    rw [Real.sq_sqrt hp.le,mul_pow,Real.sq_sqrt (by have := sub_pos.mpr hn'; positivity)] at h₂
    rw [N.einstein]
    linarith
  obtain ⟨k,hk,hv'⟩ := RoundSphere.radial_formula N.g hE h hv hl hr ht
  exact ⟨k,hk,space_form_of_meridian (N.g.inner p).toBilinForm (operator N.g p) (N.g.symm p)
    (skew N.g p) (anti N.g p) (cyclic N.g p) (invariant N.symm.parallel) v hp k hk hv'⟩

end Paper
end AncientKRF
end
