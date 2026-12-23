import KRFRank.NoDominating
import KRFRank.ProductChartFamily

/-! # The compact factor of a strict backward limit has no dominating sphere -/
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

open DifferentialGeometry.Geometry.Metric.Convergence


open Product Whole DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
set_option backward.isDefEq.respectTransparency false

variable {P : PointedRiemannianManifold.{u} (𝓡 n)} {B : TangentJ (𝓡 n) P.M}
  {u : C^∞⟮𝓡 n, P.M; ℝ⟯} {V : ℕ → TangentJ (𝓡 n) P.M}
  {p : M} {T : ℕ → ℝ} {ht : ∀ i, 0 < T i}

open Sphere
open Sphere.Dolbeault TwoPlanes

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [CompleteSpace W] [FiniteDimensional ℝ W]

/-- A holomorphic family of spheres with central member immersed and
parameter derivative spanning the target at every point of that member. -/
def DominatedSphere (J : TangentJ (𝓡 n) M) : Prop :=
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
    (_ : FiniteDimensional ℝ F) (Φ Ψ : Space F → M),
      DominatingChart J Φ ∧ DominatingChart J Ψ ∧
      ∀ z, z ≠ 0 → ∀ y, Ψ (z,y) = Φ (invChart z,y)

theorem Blowdown.no_dominated_factor (h : Blowdown F J κ p ht P B u V)
    (hs : F.KappaSolution J κ) (hn : ¬ CompactSpace M) {t : ℝ} (ht' : t ≤ 0)
    (hp : StrictBK (F.S.metric t) J)
    {d k : ℕ} {c : ℝ} {C : RicciFactor.{u} d c} {G : AncientFlow (𝓡 n) P.M}
    (hm : Product.Models C k G B) : ¬ DominatedSphere C.complex := by
  obtain ⟨e,hj,_⟩ := hm
  rintro ⟨A,_,_,_,Φ,Ψ,h₁,h₂,he⟩
  let L := WithLp.prodContinuousLinearEquiv 2 ℂ A (CSpace k)
  let : FiniteDimensional ℝ (WithLp 2 (A × CSpace k)) :=
    Module.Finite.of_surjective ((L.symm.toContinuousLinearMap.restrictScalars ℝ).toLinearMap)
      L.symm.surjective
  let : CompleteSpace (WithLp 2 (A × CSpace k)) := FiniteDimensional.completeSpace ℝ _
  apply h.no_dominating hs hn ht' hp (h₁.product e L hj) (h₂.product e L hj)
  intro z hz y
  exact congrArg (fun a => e (a,(L y).2)) (he z hz (L y).1)

end Backward
end AncientKRF
end
