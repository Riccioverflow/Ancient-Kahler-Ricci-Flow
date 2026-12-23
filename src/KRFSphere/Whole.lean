import KRFSphere.Shrinker
import KRFSphere.Limits

/-! # The case with no positive-dimensional compact factor -/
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
namespace Backward
open scoped Eternal
set_option maxHeartbeats 2400000
variable {n : ℕ}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ A : ℝ}

open Reduced MeasureTheory DifferentialGeometry.RicciFlow.Perelman
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Metric.RicciSoliton
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable [ConnectedSpace M]

open Set

theorem flat_or_sphere_free (h : F.KappaSolution J κ) {ρ : M → ℝ}
    (hr : Sphere.StrictPSH (F.S.metric 0) J ρ) (p : M)
    {T : ℕ → ℝ} (ht : ∀ i, 0 < T i) (hu : Tendsto T atTop atTop) :
    (∀ q, ComplexEuclidean F J q) ∨
      ∃ (P : PointedRiemannianManifold.{u} (𝓡 n)) (B : TangentJ (𝓡 n) P.M)
        (u : C^∞⟮𝓡 n, P.M; ℝ⟯) (V : ℕ → TangentJ (𝓡 n) P.M),
        Sphere.Shrinker P B u ∧ Sphere.SphereFreeApproximation P B V := by
  rcases flat_or_kahler_shrinker h p ht hu with hflat |
    ⟨hn,htan,c,hc,_,he,⟨_,_,hpos⟩,ψ,f,_,hJ,hw,_,_,_,_,_,⟨hf,hsol,_⟩,_,_,_,_,_,hpr,_⟩
  · exact Or.inl hflat
  let L := train h ht hu (fun _ => p)
  have ht1 : (-1 : ℝ) < 0 := by norm_num
  have hm := hc.complete (-1) ht1
  have hk := hc.kahler (-1) ht1
  have hb := hc.bk (-1) ht1
  have hcap := hc.cap (-1) ht1
  have hs := (hpos (-1) ht1).2 (space c).basepoint
  change 0 < metricScalarAt ((limit c).metric (-1)) (space c).basepoint at hs
  rw [he] at hm hk hb hcap hs
  refine Or.inr ⟨space c,complex c,⟨f,hf⟩,pulledJ c ∘ ψ,
    ⟨hc.connected,hm,hk,hb,hsol,hpr,⟨L.C,L.cp,?_⟩,
      ⟨_,hs,fun hz => hs.ne' (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ hz)⟩⟩,?_⟩
  · intro x
    simpa only [neg_neg,div_one] using hcap x
  · let D (i : ℕ) : PartialDiffeomorph (𝓡 n) (𝓡 n) (space c).M M ∞ :=
      (maps c).partialDiffeomorph (diag c (ψ i))
    apply Sphere.approximation (h.kahler 0 le_rfl) hr hJ D
    obtain ⟨_,_,hlocal⟩ := local_pullbacks c 0 zero_lt_one
    intro K hK
    filter_upwards [hw.1.tendsto_atTop.eventually (hlocal K hK)] with i hi
    obtain ⟨_,_,_,hs',hd,_,_,hj⟩ := hi
    exact ⟨hs'.trans hd,fun x hx => hj x (hs' hx)⟩

end Backward
end AncientKRF
end
