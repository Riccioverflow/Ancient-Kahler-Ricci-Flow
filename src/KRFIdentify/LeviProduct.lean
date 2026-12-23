import KRFIdentify.ExactProduct
import KRFRank.LeviBound

/-! # A quantitative sufficient condition on the right factor's Levi form -/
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
universe u v w
namespace AncientKRF.Factor
set_option maxHeartbeats 3000000
variable {n : ℕ} [NeZero n]
open scoped Eternal
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M]
  [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {T : ℕ → ℝ}
variable {o : M} {ht : ∀ i, 0 < T i}

variable {m : ℕ} [NeZero m]
  {X : Type v} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]
  [IsManifold (𝓡 m) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [ConnectedSpace X]
  {G : AncientFlow (𝓡 m) X} {U : TangentJ (𝓡 m) X} {κ : ℝ}
variable {j : ℕ}
  {Z : Type w} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin j)) Z]
  [IsManifold (𝓡 j) ∞ Z] [T2Space Z] [SigmaCompactSpace Z]
  [ConnectedSpace Z]
  {P : AncientFlow (𝓡 j) Z} {W : TangentJ (𝓡 j) Z} {q : X}

open Whole
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
variable {a : ℝ → SmoothRiemannianMetric (𝓡 n) M}
    {b : ℝ → SmoothRiemannianMetric (𝓡 m) X}


open Backward

theorem split_levi (hp : P.KappaSolution W κ)
    (e : (M × X) ≃ₘ⟮(𝓡 n).prod (𝓡 m),𝓡 j⟯ Z) (hj : Preserves e W J U)
    (he : ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) e = (a t).prod (b t))
    {D : ℝ} (hd : 0 < D)
    (hf : ∃ᶠ T : ℝ in atTop, ∃ ρ, Sphere.StrictPSH (b 0) U ρ ∧
      LeviBound (b 0) U ρ (b (-T)) D) :
    (∃ (F : AncientFlow (𝓡 n) M) (G : AncientFlow (𝓡 m) X),
      F.S.metric = a ∧ G.S.metric = b ∧
      F.KappaSolution J (κ / unitVol m) ∧ G.KappaSolution U (κ / unitVol n) ∧
      (∀ x, ComplexEuclidean G U x) ∧
      ∃ (k : ℕ) (_ : m = 2*k)
        (f : (M × CSpace k) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ,CSpace k),𝓡 j⟯ Z),
        (∀ x v, mfderiv ((𝓡 n).prod 𝓘(ℝ,CSpace k)) (𝓡 j) f x (Cover.modelRotation J k x v) =
          W (f x) (mfderiv ((𝓡 n).prod 𝓘(ℝ,CSpace k)) (𝓡 j) f x v)) ∧
        ∀ t ≤ 0, pullbackMetricCross (P.S.metric t) f =
          (F.S.metric t).prod (euclideanMetric (E := CSpace k))) := by
  let p := Classical.arbitrary M
  let q := Classical.arbitrary X
  obtain ⟨_,G,_,hG,_,_,_,hk',_,_⟩ := inherit_flows hp e hj he p q
  have hU : IsKahler (b 0) U := by rw [← hG]; exact hk' 0 le_rfl
  apply split_comparable_exact hp e hj he hd
  exact hf.mono fun _ ⟨_,hρ,hb⟩ => levi_comparable hU hρ hb

end AncientKRF.Factor
end
