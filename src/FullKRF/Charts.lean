import FullKRF.Extract
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions

/-! # Global extensions of the local pullbacks -/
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable [T2Space (TangentBundle (𝓡 n) M)]
variable {B : Blowups J κ}
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.RicciFlow.Compactness.Fields

def Blowups.pointed (B : Blowups J κ) : PointedFlowSeq.{u} (𝓡 n) :=
  ⟨RealTimeInterval.infiniteClosed 0 0 le_rfl,
    fun i => { M := M, basepoint := B.point i, S := (B.flow i).S,
               isSolution := (B.flow i).onPast }⟩

namespace Extract
variable (c : Extract B)

def index (i : ℕ) := c.f (c.ψ i)
def map (i : ℕ) : c.P.M → M := c.maps.map (c.ψ i)
def chart (i : ℕ) : PartialDiffeomorph (𝓡 n) (𝓡 n) c.P.M M ∞ :=
  c.maps.partialDiffeomorph (c.ψ i)

theorem increasing : StrictMono c.index := c.mono.comp c.strict

theorem center (i : ℕ) : c.map i c.P.basepoint = B.point (c.index i) :=
  c.maps.basepoint_map (c.ψ i)

def pulled (t : ℝ) (i : ℕ) (x : c.P.M) (v w : TangentSpace (𝓡 n) x) :=
  ((B.flow (c.index i)).S.metric t).inner (c.map i x)
    (mfderiv (𝓡 n) (𝓡 n) (c.map i) x v) (mfderiv (𝓡 n) (𝓡 n) (c.map i) x w)

theorem extension :
    ∃ G : ℕ → ℝ → SmoothRiemannianMetric (𝓡 n) c.P.M,
      ∀ K : Set c.P.M, IsCompact K → ∀ᶠ i in atTop,
        ∃ U : Set c.P.M, IsOpen U ∧ K ⊆ U ∧ U ⊆ (c.chart i).source ∧
          ∀ t : ℝ, ∀ x ∈ U, ∀ v w, (G i t).inner x v w = c.pulled t i x v w := by
  let H : PointedCGHMaps B.pointed c.P c.f :=
    ⟨c.maps.partialDiffeomorph,c.maps.source_exhausts,c.maps.base_mem,c.maps.basepoint_map⟩
  exact exists_pointed_pullback_metric_extensions (H.compSubseq c.ψ c.strict)

def localMetric (k i : ℕ) (hi : c.N k ≤ c.ψ i) (t : ℝ) :=
  localPullMetric (((B.flow (c.index i)).S.metric t).restrictOpen (⊤ : Opens M))
    (c.φ k (c.ψ i) hi) (c.localMap k (c.ψ i) hi)

theorem local_inner (k i : ℕ) (hi : c.N k ≤ c.ψ i) (t : ℝ) (x : c.V k)
    (v w : TangentSpace (𝓡 n) x) :
    (c.localMetric k i hi t).inner x v w = c.pulled t i x v w := by
  have hf : c.φ k (c.ψ i) hi = fun z : c.V k => (⟨c.map i z,trivial⟩ : (⊤ : Opens M)) :=
    funext fun z => Subtype.ext (c.agree k (c.ψ i) hi z)
  have hd (a : TangentSpace (𝓡 n) x) :
      mfderiv (𝓡 n) (𝓡 n) (fun z : c.V k => (⟨c.map i z,trivial⟩ : (⊤ : Opens M))) x a =
        mfderiv (𝓡 n) (𝓡 n) (c.map i) x a := by
    rw [← DifferentialGeometry.Topology.mfderiv_subtypeVal_comp (⊤ : Opens M)]
    have h₁ : MDifferentiableAt (𝓡 n) (𝓡 n) (Subtype.val : c.V k → c.P.M) x :=
      (contMDiff_subtype_val (I := 𝓡 n) (U := c.V k) (n := ∞)).mdifferentiableAt (by decide)
    have h₂ : MDifferentiableAt (𝓡 n) (𝓡 n) (c.map i) (x : c.P.M) :=
      (c.chart i).mdifferentiableAt (by decide) (c.source k _ hi x.property)
    have hc := mfderiv_comp_apply x h₂ h₁ a
    simp only [mfderiv_subtype_val_apply] at hc
    exact hc
  unfold localMetric
  rw [localPullMetric_inner,hf,hd,hd]
  rfl

end Extract

end Paper
end AncientKRF
end
