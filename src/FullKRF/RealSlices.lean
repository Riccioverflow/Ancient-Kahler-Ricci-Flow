import FullKRF.RealShrink
import FullKRF.RealRatio
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Operations

/-! # Every normalized slice of a fixed-center blow-down is a shrinker -/
noncomputable section
open Bundle Manifold Filter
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
namespace AncientKRF
namespace RealBackward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ} [NeZero n]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [T2Space (TangentBundle (𝓡 n) M)]
  {F : AncientFlow (𝓡 n) M} {κ A : ℝ}
  {B : Train F κ}

open RealReduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

open Set

open DifferentialGeometry.Geometry.Metric.Convergence

variable {τ : ℝ} {σ : ℕ → ℕ}


open Identify
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

theorem anchor_charts (c : Seed B) (p : M) (hp : ∀ i, B.p i = p) :
    Charts (space c).metric (space c).basepoint
      (fun i => Reduced.slice F 0 (B.pos (index c i))) p
      (fun i => (maps c).partialDiffeomorph (diag c i)) := by
  have hh := ratio_charts c one_pos strictMono_id p hp
  have he : (ratioPoint c one_pos).metric = (space c).metric := by
    change scaleMetric (1:ℝ)⁻¹ (inv_pos.mpr one_pos) (metric c (-1+1)) = _
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [scaleMetric_inner,inv_one,one_mul,neg_add_cancel,initial]
  rw [he] at hh
  have ht (i : ℕ) :
      Reduced.slice F 0 (mul_pos (B.pos (index c i)) one_pos) =
        Reduced.slice F 0 (B.pos (index c i)) := by
    simp only [Reduced.slice,mul_one]
  simp only [id_eq,ht] at hh
  exact hh

theorem ratio_shrinker (c : Seed B) (p : M) (hp : ∀ i, B.p i = p) (hd : 2 ≤ n)
    (hτ : 0 < τ) :
    ∃ f : C^∞⟮𝓡 n,(space c).M;ℝ⟯, Paper.RicciShrinker (ratioPoint c hτ).metric f := by
  let : ConnectedSpace M := c.sourceConn
  let : ConnectedSpace (ratioPoint c hτ).M := c.targetConn
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let T := fun i => B.T (index c i) * τ
  have ht (i : ℕ) : 0 < T i := mul_pos (B.pos _) hτ
  have hu : Tendsto T atTop atTop := (full c).scales.atTop_mul_const hτ
  let A := train B.sol B.decay ht hu (fun _ => p)
  obtain ⟨d⟩ := seed_exists A
  let : ConnectedSpace (space d).M := d.targetConn
  have hA : ∀ i, A.p i = p := fun _ => rfl
  have a := ratio_charts c hτ (increasing d) p hp
  have b := anchor_charts d p hA
  have hc : RiemannianMetricComplete (ratioPoint c hτ).metric := ⟨ratio_complete c hτ⟩
  obtain ⟨e,_,he⟩ := a.identify b hc ⟨d.compactness.limit_complete⟩
    (Diffeomorph.refl (𝓡 n) M ∞) rfl (fun i => pullbackMetricCross_refl _)
  obtain ⟨f,hf⟩ := anchor_shrinker d p hA hd
  have hsol := gradientRicciSoliton_pullbackCross hf.equation e
  rw [he] at hsol
  obtain ⟨b,hb,_⟩ := gradientRicciSoliton_existsUnique_hamiltonNormalized_add_const hsol one_ne_zero
  exact ⟨_,hc,gradientRicciSoliton_add_const hsol b,fun x => (hb x).trans (one_mul _)⟩

end RealBackward
end AncientKRF
end
