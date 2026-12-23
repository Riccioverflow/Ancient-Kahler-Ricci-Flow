import KRFFactor.UniformRicci
import KRFFactor.Fiber

/-! # A compact positive Ricci slice in the approximating manifolds -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
universe u
namespace AncientKRF.Factor
set_option maxHeartbeats 1600000
variable {n : ℕ}
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

namespace MarkedLimit

set_option backward.isDefEq.respectTransparency false
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
variable (c : MarkedLimit F o ht) {B : TangentJ (𝓡 n) c.P.M} {D : ℝ}



variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [FiniteDimensional ℝ D] [CompleteSpace D]
  {N : Type*} [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ,D) ∞ N]
  [T2Space N] [CompactSpace N] {b : SmoothRiemannianMetric 𝓘(ℝ,D) N}

local notation "I" => 𝓘(ℝ,D)

theorem transfer_slice (hk : F.Kahler J) (hb : F.HasBK J)
    (hp : ∀ x, ∀ v : TangentSpace I x, v ≠ 0 → 0 < ricciTensor b x v v)
    {f : N → c.P.M} (hf : ContMDiff I (𝓡 n) ∞ f)
    (hg : ∀ x v w, c.P.metric.inner (f x) (mfderiv I (𝓡 n) f x v)
      (mfderiv I (𝓡 n) f x w) = b.inner x v w)
    (hr : ∀ x v, ricciTensor c.P.metric (f x) (mfderiv I (𝓡 n) f x v)
      (mfderiv I (𝓡 n) f x v) = ricciTensor b x v v) :
    ∀ᶠ i in atTop, ContMDiff I (𝓡 n) ∞ (c.D i ∘ f) ∧
      ∀ x, ∀ v : TangentSpace I x, v ≠ 0 →
        let w := mfderiv I (𝓡 n) (c.D i ∘ f) x v
        0 < ricciTensor (F.S.metric (-T (c.σ i))) (c.D i (f x)) w w := by
  obtain ⟨a,ha,hb'⟩ := uniform_positive_ricci hp
  obtain ⟨G,hG,hm⟩ := c.models
  have hK := isCompact_range hf.continuous
  filter_upwards [c.source hK,hm _ hK,metric_transfer hG hK ha] with i hs hi hu
  obtain ⟨W,ho,hw,he⟩ := hi
  let O : TopologicalSpace.Opens c.P.M := ⟨W ∩ (c.D i).source,ho.inter (c.D i).open_source⟩
  have hc (x : N) := (c.D i).contMDiffOn.contMDiffAt
    ((c.D i).open_source.mem_nhds (hs (mem_range_self x)))
  refine ⟨fun x => (hc x).comp x (hf x),?_⟩
  intro x v hv
  have hd : mfderiv I (𝓡 n) f x v ≠ 0 := by
    intro hz
    have h := hg x v v
    rw [hz,map_zero] at h
    exact (b.pos x v hv).ne h
  have hl := hu (f x) (mem_range_self x) _ hd (by rw [hg,hr]; exact hb' x v)
  have h := positive_in_chart (c.kahler_slice hk i) (c.bk_slice hk hb i) (c.D i)
    O (fun _ h => h.2) (fun y hy => he y hy.1)
    ⟨hw (mem_range_self x),hs (mem_range_self x)⟩ hl
  rw [slice,F.dilate_metric,zero_sub,mul_neg_one,ricciTensor_scaleMetric] at h
  dsimp only
  rw [mfderiv_comp_apply x ((hc x).mdifferentiableAt (by decide))
    (hf.mdifferentiableAt (by decide))]
  exact h

end MarkedLimit
end AncientKRF.Factor
end
