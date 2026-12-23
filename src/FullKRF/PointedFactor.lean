import FullKRF.CompactBlock
import FullKRF.FlowPointed

/-! # Uniform bounds on sequences of pointed irreducible factors -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : KahlerSequence.{u} n κ}


open TwoPlanes

structure PointedFactor (n : ℕ) (κ : ℝ) where
  lower : 2 ≤ n
  X : Type u
  [top : TopologicalSpace X]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [smooth : IsManifold (𝓡 n) ∞ X]
  [sep : T2Space X]
  [sigma : SigmaCompactSpace X]
  [compact : CompactSpace X]
  [conn : ConnectedSpace X]
  F : AncientFlow (𝓡 n) X
  J : TangentJ (𝓡 n) X
  sol : F.KappaSolution J κ
  p : X
  irr : NoCompactSplit (F.S.metric 0)
  upper : F.S.scalar 0 p ≤ 1

attribute [instance] PointedFactor.top PointedFactor.charts PointedFactor.smooth
  PointedFactor.sep PointedFactor.sigma PointedFactor.compact PointedFactor.conn

namespace PointedFactor
variable (A : PointedFactor.{u} n κ)

abbrev g := A.F.S.metric 0
abbrev scalar := A.F.S.scalar 0 A.p

include A in
theorem nz : NeZero n := ⟨by have := A.lower; omega⟩

def block : CompactBlock.{u} where
  d := n
  nz := A.nz
  X := A.X
  F := A.F
  J := A.J
  c := κ
  sol := A.sol

theorem positive : 0 < A.scalar := by
  have hp := (A.block.einstein A.irr).1
  rw [← A.block.constant A.p] at hp
  exact hp

theorem einstein : Einstein A.g (A.scalar/n) := by
  have he := (A.block.einstein A.irr).2
  rw [← A.block.constant A.p] at he
  exact he

theorem past (ht : t ≤ 0) (x : A.X) : A.F.S.scalar t x ≤ 1 := by
  let : IsManifold (𝓡 n) 1 A.X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
  let : T2Space (TangentBundle (𝓡 n) A.X) := inferInstance
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact A.nz.out⟩
  have h := A.sol
  have hs := AncientFlow.scalar_monotone_of_bounded h.kahler h.bk h.bounded x
    (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) ht
  exact (hs.trans_eq (h.theorem_3_3.scalar_constant le_rfl x A.p)).trans A.upper

def sequence (Q : ℕ → PointedFactor.{u} n κ) : KahlerSequence.{u} n κ where
  M i := (Q i).X
  tb i := by
    let : IsManifold (𝓡 n) 1 (Q i).X := IsManifold.of_le (I := 𝓡 n) (n := ∞) (by decide)
    infer_instance
  J i := (Q i).J
  flow i := (Q i).F
  point i := (Q i).p
  data i := ⟨(Q i).sol.kahler,(Q i).sol.bk,(Q i).sol.nc⟩
  upper i s hs y _ := ((Q i).past hs.2 y).trans (by norm_num)

end PointedFactor

end Paper
end AncientKRF
end
