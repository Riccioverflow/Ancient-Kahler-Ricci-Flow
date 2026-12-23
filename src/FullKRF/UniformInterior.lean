import FullKRF.InteriorMatch
import FullKRF.DistinctProjection

/-! # Uniform distinct normalized holomorphic matches with differential estimates at every common point -/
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

open PointedFactor CurvatureTrace Rigidity
open DifferentialGeometry.Geometry.Curvature.Bounds
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace Overlap
variable {n m : ℕ} {κ ε : ℝ}

namespace Interior
variable {a r δ : ℝ}

theorem good_eventually (n m : ℕ) (κ : ℝ) (ha : 0 < a) (hr : 0 < r) (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p : Interior.{u} n m κ ε, p.Good a r δ := by
  by_contra hf
  have hh : ∃ᶠ ε in 𝓝[>] (0:ℝ), Small n m ε ∧
      ∃ p : Interior.{u} n m κ ε, ¬ p.Good a r δ := by
    have ht := (show ∃ᶠ ε in 𝓝[>] (0:ℝ),
      ¬ ∀ p : Interior.{u} n m κ ε, p.Good a r δ from not_eventually.mp hf)
    exact (ht.and_eventually (small n m)).mono fun _ h => ⟨h.2,not_forall.mp h.1⟩
  obtain ⟨e,ht,he⟩ := exists_seq_forall_of_frequently hh
  choose q hq using fun i => (he i).2
  obtain ⟨σ,h,A,B,hA,hB⟩ := rigid q
  obtain ⟨i,hi⟩ := one_good A hA B hB ha hr hd (fun i => (he (σ i)).1)
    ((ht.mono_right nhdsWithin_le_nhds).comp h.tendsto_atTop)
  exact hq (σ i) hi

theorem Good.find {p : Interior.{u} n m κ ε} (hp : p.Good a r δ)
    {i : Fin p.P.P.count} (hi : a ≤ p.P.P.s i) :
    ∃ j, p.Strong i j δ := by
  obtain ⟨f,_,h⟩ := hp
  exact ⟨_,(h ⟨i,hi⟩).2.2⟩

theorem Good.upgrade {p : Interior.{u} n m κ ε} (hp : p.Good a r δ)
    {i : Fin p.P.P.count} {j : Fin p.Q.P.count}
    (hi : a ≤ p.P.P.s i) (hd : δ ≤ 1/8) (hj : p.Large i j) : p.Strong i j δ := by
  obtain ⟨k,hk⟩ := hp.find hi
  exact hj.eq hk hd ▸ hk

end Interior
end Overlap

end Paper
end AncientKRF
end
