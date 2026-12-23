import FullKRF.ProductCompactness

/-! # Product convergence with the subsequence absorbed into the original data -/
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


variable {m : ℕ} {Q : ℕ → PointedModel.{u} n m κ}
    {D : ∀ i, MarkedFactors (Q i).H (Q i).J m}

structure Aligned (Q : ℕ → PointedModel.{u} n m κ)
    (D : ∀ i, MarkedFactors (Q i).H (Q i).J m) where
  marked : ∀ i, ProductMarking (Q i).J m κ (D i)
  b : ℝ
  pos : 0 < b
  flows : ∀ i, (D i).HasFlows b
  k : ℕ
  dim : Fin k → ℕ
  idx : ∀ i, Fin k ≃ Fin (D i).count
  fixed : ∀ i j, ((D i).B (idx i j)).d = dim j
  top : Fin k
  maximal : ∀ i, idx i top = (D i).top
  P : PointedModel.{u} n m κ
  pointed : PointedModel.Convergence Q P id
  L : ∀ j, FactorLimit.{u} (dim j) b
  conv : ∀ j, PointedFactor.Convergence (fun i =>
    MarkedFactors.factorAt (marked i) (flows i) (Q i).p (idx i j) (fixed i j)) (L j)

def Aligned.asFactorwise (A : Aligned Q D) : Factorwise Q D where
  marked := A.marked
  b := A.b
  pos := A.pos
  flows := A.flows
  I := ⟨id,strictMono_id,A.k,A.dim,A.idx,A.fixed,A.top,A.maximal⟩
  P := A.P
  pointed := A.pointed
  L := A.L
  conv := A.conv

def Factorwise.align (c : Factorwise Q D) {σ : ℕ → ℕ} (h : StrictMono σ) :
    Aligned (Q ∘ c.I.σ ∘ σ) (fun i => D (c.I.σ (σ i))) where
  marked i := c.marked (c.I.σ (σ i))
  b := c.b
  pos := c.pos
  flows i := c.flows (c.I.σ (σ i))
  k := c.I.k
  dim := c.I.dim
  idx i := c.I.idx (σ i)
  fixed i := c.I.fixed (σ i)
  top := c.I.top
  maximal i := c.I.maximal (σ i)
  P := c.P
  pointed := {
    chart i := c.pointed.chart (σ i)
    base i := c.pointed.base (σ i)
    center i := c.pointed.center (σ i)
    targets R hR := h.tendsto_atTop.eventually (c.pointed.targets R hR)
    G := c.pointed.G ∘ σ
    L := c.pointed.L ∘ σ
    metric := c.pointed.metric.comp_subseq h
    complex := c.pointed.complex.comp_subseq h
    pull K hK := h.tendsto_atTop.eventually (c.pointed.pull K hK) }
  L := c.L
  conv j := (c.conv j).subseq h

end Paper
end AncientKRF
end
