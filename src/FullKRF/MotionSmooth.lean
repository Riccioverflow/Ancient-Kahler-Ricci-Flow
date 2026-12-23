import FullKRF.MotionCharts
import DifferentialGeometry.Geometry.Metric.ChartLipschitz
import DifferentialGeometry.Geometry.Comparison.Distance.Eikonal

/-! # Uniform mixed difference estimate on compact Riemannian manifolds -/
noncomputable section
open Set Filter
open scoped Topology
namespace AncientKRF
namespace Paper
namespace Conjugacy
set_option maxHeartbeats 850000

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Motion
open Bundle Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Manifold ENNReal
open _root_.Metric
variable {X : Type*} [MetricSpace X]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H X] [IsManifold I ∞ X]
  [RiemannianBundle (fun x : X => TangentSpace I x)]
  [IsRiemannianManifold I X]
  [IsContinuousRiemannianBundle E (fun x : X => TangentSpace I x)]




variable [CompactSpace X]

theorem smooth_mixed {K : X → X → ℝ}
    (hk : ContMDiff (I.prod I) 𝓘(ℝ,ℝ) ∞ (fun p : X × X => K p.1 p.2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x z y w, dist x z ≤ δ →
      |(K x w - K x y) - (K z w - K z y)| ≤ ε * dist w y := by
  apply uniform_mixed hk.continuous hε
  intro x y
  have hc (p : X) : ContinuousAt (extChartAt I p) p :=
    (contMDiffAt_extChartAt (I := I) (n := ∞)).continuousAt
  have he (p : X) : ∀ᶠ q in 𝓝 p, (extChartAt I p).symm (extChartAt I p q) = q :=
    (eventually_mem_set.mpr (extChartAt_source_mem_nhds (I := I) p)).mono
      (fun _ h => (extChartAt I p).left_inv h)
  let : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by decide)
  have hl := DifferentialGeometry.Geometry.Metric.exists_lipschitzOnWith_extChartAt
    (I := I) y
  refine chart_mixed K _ _ (hc x) (hc y) (he x) (he y) hl ?_ hε
  have hs (p : X) : ContMDiffAt 𝓘(ℝ,E) I ∞ (extChartAt I p).symm (extChartAt I p p) :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt (extChartAt_target_mem_nhds p)
  let q := (extChartAt I x x,extChartAt I y y)
  have h₁ : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ Prod.fst q := contDiffAt_fst.contMDiffAt
  have h₂ : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ Prod.snd q := contDiffAt_snd.contMDiffAt
  exact (hk.contMDiffAt.comp q (((hs x).comp q h₁).prodMk ((hs y).comp q h₂))).contDiffAt

end Motion

end Conjugacy

end Paper
end AncientKRF
end
