import FullKRF.PicNatural
import FullKRF.ShrinkStrictModel
import FullKRF.ParallelEndpoint

/-! # Rigidity of a strictly PIC₂ Einstein slice in arbitrary dimension -/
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
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open Symmetry
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
variable [ConnectedSpace M] [CompactSpace M]

theorem floor.round_slice (hf : floor G (1/n)) (hd : 3 ≤ n)
    (hc : RiemannianMetricComplete G) (hp : ∀ x, 0 < metricScalarAt G x)
    (hi : Strict G 0) :
    ParallelCurvature G ∧ ∃ r : ℝ, 0 < r ∧ ∀ y, ∀ a b c : TangentSpace Iₙ y,
      riemannOp (leviCivitaConnection G) y a b c =
        r • (G.inner y b c • a - G.inner y a c • b) := by
  let : NeZero n := ⟨by omega⟩
  have hn (y : M) : RealPropagation.RicNonneg G y :=
    ((strict_iff.mp hi).weak y).ricci y
  obtain ⟨R,hR⟩ := hf.constant hn (by omega)
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  let s := 2*(R/n)
  have h₁ := (hp p).trans_eq (hR p)
  have hs : 0 < s := by unfold s; positivity
  let H := scaleMetric s hs G
  have he (y : M) (a b : TangentSpace Iₙ y) :
      ricciTensor H y a b = 1/2 * H.inner y a b := by
    unfold H
    rw [ricciTensor_scaleMetric,scaleMetric_inner,hf.einstein (hn y),hR]
    unfold s
    ring
  have h := RicciShrinker.of_einstein (RiemannianMetricComplete.scaleMetric hc _ hs) he
  have ht := strict_iff.mp (hi.scale hs)
  have hpar := (h.centered_iff_parallel ht.weak).mp (lemma_2_3_strict h ht)
  have hr := h.round_model hd ht
  refine ⟨?_,_,mul_pos hr.pos hs,?_⟩
  · rw [parallel_iff] at hpar ⊢
    intro y
    have hy := hpar y
    rw [curvDerivNorm_scaleMetric] at hy
    exact (div_eq_zero_iff.mp hy).resolve_right (by positivity)
  intro y a b c
  have hz := hr.op y a b c
  simp only [lcConn_scaleMetric,scaleMetric_inner] at hz
  simp only [hz,mul_smul,smul_sub]

end Deform

end Isotropic

end Paper
end AncientKRF
end
