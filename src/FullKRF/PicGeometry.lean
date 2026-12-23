import FullKRF.PicTest
import KRFRank.PolarContraction

/-! # The strict Hamilton reaction estimate in a tangent space -/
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

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.TensorField

def value (A : Tensor0SSpace 4 (𝓡 n) x) (u v : Cx) :=
  (extendCurvature (fun a b c d => A (vec4 a b c d)) (starVec u) (starVec v) u v).re

omit [SigmaCompactSpace M]

theorem value_rm (G : SmoothRiemannianMetric (𝓡 n) M) (u v : Cx) :
    value (metricRm04 G x) u v = -sec G u v := by
  simp [value,sec,extendCurvature,extendPair,paperRm,metricRm04StandardAt_apply,metricRm04_apply]
  ring

theorem value_reaction (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (z w : Vec (Fin d)) :
    (coordinates G e).reaction z w =
      2 * value (curvatureQuadraticCombination G (metricRm04 G) x) (lift e z) (lift e w) := by
  have h : (fun a b c d => curvatureQuadraticCombination G (metricRm04 G) x
      (vec4 a b c d)) = total e (paperRm G x) := by
    funext a b c d
    rw [Sectional.polar_combination G x e he,Finset.sum_comm]
    rfl
  rw [coordinates,frame_reaction,value,h]

theorem reaction (hr : rmNorm G x ≤ L)
    (hp : bil G u v = 0 → 0 ≤ sec G u v) (hz : bil G u u = 0)
    (hu : mag G u = 1) (hv : mag G v = 1)
    (hα : 0 ≤ α) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (h : Good G x α δ) (he : test G α δ u v = 0) :
    α^2 * ‖bil G u v‖^2 <
      2 * value (curvatureQuadraticCombination G (metricRm04 G) x) u v + cost n (4*L) * δ := by
  obtain ⟨e,hb⟩ := exists_orthonormal_basis G x
  obtain ⟨z,rfl⟩ := lift_onto hb u
  obtain ⟨w,rfl⟩ := lift_onto hb v
  rw [mag_lift hb] at hu hv
  rw [bil_lift hb] at hz
  rw [bil_lift hb,sec_lift] at hp
  rw [test_lift hb] at he
  have hh := Form.reaction_contact (frame_bound hb hr) hp hz hu hv hα hδ hδ'
    (h.frame_test hb) he
  have hn : Module.finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  rw [value_reaction hb,Fintype.card_fin,congrArg (fun k => cost k (4*L)) hn] at hh
  rwa [bil_lift hb]

end Isotropic

end Paper
end AncientKRF
end
