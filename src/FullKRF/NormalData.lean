import FullKRF.FiberInverse
import FullKRF.FrameExtension

/-! # Inverse coordinates on a common system of normal balls -/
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


variable {r : ℝ}

/-- Normal coordinates with a common radius. Individual choices of frames
are pointwise and carry no joint smoothness requirement. -/
structure NormalData (G : SmoothRiemannianMetric (𝓡 n) M) (r : ℝ) where
  exp : TangentBundle (𝓡 n) M → M
  smooth : ContMDiff (𝓡 n).tangent (𝓡 n) ∞ exp
  zero : ∀ p, exp ⟨p,0⟩ = p
  frame : ∀ p : M, 𝔼 ≃ₗ[ℝ] TangentSpace (𝓡 n) p
  norm : ∀ p v, Real.sqrt (G.inner p (frame p v) (frame p v)) = ‖v‖
  localDiff : ∀ p, IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞
    (fun u => exp ⟨p,frame p u⟩) (Metric.ball 0 r)
  inj : ∀ p, InjOn (fun u => exp ⟨p,frame p u⟩) (Metric.ball 0 r)
  image : ∀ p, (fun u => exp ⟨p,frame p u⟩) '' Metric.ball 0 r = riemannianBallOf G p r

namespace NormalData
omit [T2Space M]
variable (D : NormalData G r)

def normal (p : M) (v : 𝔼) : M := D.exp ⟨p,D.frame p v⟩

def coord (p q : M) := Function.invFunOn (D.normal p) (Metric.ball 0 r) q

def log (z : M × M) : TangentBundle (𝓡 n) M :=
  ⟨z.1,D.frame z.1 (D.coord z.1 z.2)⟩

theorem coord_spec {p q : M} (h : q ∈ riemannianBallOf G p r) :
    D.coord p q ∈ Metric.ball 0 r ∧ D.normal p (D.coord p q) = q := by
  have he : ∃ u ∈ Metric.ball 0 r, D.normal p u = q := by
    rw [← D.image p] at h
    exact h
  exact ⟨Function.invFunOn_mem he,Function.invFunOn_eq he⟩

theorem log_exp (p : M) (v : TangentSpace (𝓡 n) p)
    (hv : Real.sqrt (G.inner p v v) < r) :
    D.log (p,D.exp ⟨p,v⟩) = ⟨p,v⟩ := by
  obtain ⟨u,rfl⟩ := (D.frame p).surjective v
  rw [D.norm] at hv
  have hu : u ∈ Metric.ball 0 r := by simpa using hv
  have he : D.coord p (D.normal p u) = u := (D.inj p).leftInvOn_invFunOn hu
  change (⟨p,D.frame p (D.coord p (D.normal p u))⟩ : TangentBundle (𝓡 n) M) = _
  rw [he]

end NormalData
end ShortArc

end Paper
end AncientKRF
end
