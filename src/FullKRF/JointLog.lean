import FullKRF.NormalData

/-! # Smoothness of the short inverse vector as both endpoints vary -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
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
namespace ShortArc
omit [SigmaCompactSpace M]
local notation "𝔼" => EuclideanSpace ℝ (Fin n)
open DifferentialGeometry.Topology.Manifold

namespace NormalData
variable {r : ℝ} (D : NormalData G r)


theorem smooth_log_normal (p : M) (u : 𝔼) (hu : u ∈ Metric.ball 0 r) :
    ContMDiffAt ((𝓡 n).prod (𝓡 n)) (𝓡 n).tangent ∞ D.log (p,D.normal p u) := by
  obtain ⟨V,hV,he⟩ := extend_frame p (D.frame p).toLinearMap
  let W := fun z : M × 𝔼 => (⟨z.1,V z⟩ : TangentBundle (𝓡 n) M)
  let f := D.exp ∘ W
  let A := fun z : M × 𝔼 => (z.1,f z)
  have hh : (fun w => f (p,w)) = D.normal p := by
    funext w
    change D.exp ⟨p,V (p,w)⟩ = _
    rw [he]
    rfl
  have hd : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (fun w => f (p,w)) u := by
    rw [hh]
    exact D.localDiff p ⟨u,hu⟩
  have hi : IsLocalDiffeomorphAt ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞ A (p,u) :=
    pair_local (D.smooth.comp hV) p u hd
  have hp : A (p,u) = (p,D.normal p u) := Prod.ext rfl (congrFun hh u)
  have hv : FormPower.Along (n := n) ((𝓡 n).prod (𝓡 n)) (fun z : M × 𝔼 => z.1) V := hV
  have hc := (hv.inner_smooth hv G).continuous.sqrt
  have hl : Real.sqrt (G.inner p (V (p,u)) (V (p,u))) < r := by
    rw [he]
    change Real.sqrt (G.inner p (D.frame p u) (D.frame p u)) < r
    rw [D.norm]
    simpa using hu
  have hloc : ∀ᶠ z in 𝓝 (p,u), D.log (A z) = W z := by
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hl)] with z hz
    exact D.log_exp z.1 (V z) hz
  rw [← hp]
  have hs := hi.contMDiffOn_localInverse.contMDiffAt
    (hi.localInverse_open_source.mem_nhds hi.localInverse_mem_source)
  have ht : Tendsto hi.localInverse (𝓝 (A (p,u))) (𝓝 (p,u)) := by
    simpa only [hi.localInverse_left_inv hi.localInverse_mem_target] using hi.continuousAt_localInverse.tendsto
  apply ((hV _).comp (A (p,u)) hs).congr_of_eventuallyEq
  filter_upwards [hi.localInverse_eventuallyEq_right,ht.eventually hloc] with q hq hq'
  change A (hi.localInverse q) = q at hq
  exact (congrArg D.log hq.symm).trans hq'

theorem smooth_log (p q : M) (h : q ∈ riemannianBallOf G p r) :
    ContMDiffAt ((𝓡 n).prod (𝓡 n)) (𝓡 n).tangent ∞ D.log (p,q) := by
  obtain ⟨hu,hq⟩ := D.coord_spec h
  exact hq ▸ D.smooth_log_normal p _ hu

end NormalData
end ShortArc

end Paper
end AncientKRF
end
