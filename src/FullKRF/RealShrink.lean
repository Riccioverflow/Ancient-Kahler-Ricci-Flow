import FullKRF.RealSoliton

/-! # Normalized shrinkers at the anchor of every marked limit -/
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


variable [ConnectedSpace M]

theorem anchor_shrinker (c : Seed B) (p : M) (hp : ∀ i, B.p i = p) (hd : 2 ≤ n) :
    ∃ f : C^∞⟮𝓡 n,(space c).M;ℝ⟯, Paper.RicciShrinker (space c).metric f := by
  obtain ⟨φ,ℓ,_,hl⟩ := extract_window c p hp strictMono_id
  have hm := mass_on_window c p hp hd _ _ hl
  obtain ⟨hf,he,hn⟩ := shrinker_at_one c p hl hm (f := ℓ 1) rfl
  refine ⟨⟨ℓ 1,hf⟩,⟨c.compactness.limit_complete⟩,he,fun x => ?_⟩
  exact (hn x).trans (one_mul _)

/-- The convergence, positive scalar curvature and normalization are for
the very same limit, with arbitrary positive scales tending to infinity. -/
theorem fixed_shrinker (h : Paper.RealKappa F κ) (hi : F.IsTypeI)
    (hn : Paper.Nonflat F) (p : M) {T : ℕ → ℝ}
    (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    ∃ c : Seed (train h hi ht hu (fun _ => p)), CompleteLimit c ∧
      (limit c).metric (-1) = (space c).metric ∧
      (∃ d > (0:ℝ), ∀ s < (0:ℝ), d ≤ (-s)*(limit c).scalar s (space c).basepoint ∧
        ∀ x, 0 < (limit c).scalar s x) ∧
      ∃ f : C^∞⟮𝓡 n,(space c).M;ℝ⟯, Paper.RicciShrinker (space c).metric f := by
  obtain ⟨c,hc⟩ := blowdown h hi ht hu (fun _ => p)
  have hd := hn.two_le
  obtain ⟨a,ha,x,hx⟩ := hn
  refine ⟨c,hc,?_,all_times c p (fun _ => rfl) ha hx,anchor_shrinker c p (fun _ => rfl) hd⟩
  change metric c (-1+1) = _
  rw [neg_add_cancel,initial]

end RealBackward
end AncientKRF
end
