import FullKRF.FormAlong

/-! # Openness of a strict pointwise lower bound witnessed by some tangent vector -/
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

open FormPower
variable {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 d) N}

omit [SigmaCompactSpace M] [T2Space N] in
theorem isOpen_large_derivative (G : SmoothRiemannianMetric (𝓡 n) M)
    (H : SmoothRiemannianMetric (𝓡 d) N)
    {f : M → N} (hf : ContMDiff (𝓡 n) (𝓡 d) ∞ f) :
    IsOpen {x : M | ∃ v : TangentSpace (𝓡 n) x,
      G.inner x v v / 2 < H.inner (f x) (mfderiv (𝓡 n) (𝓡 d) f x v)
        (mfderiv (𝓡 n) (𝓡 d) f x v)} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨v,hv⟩
  obtain ⟨Y,hy⟩ := ContMDiffSection.exists_eq_at (I := 𝓡 n)
    (F := EuclideanSpace ℝ (Fin n)) (V := (TangentSpace (𝓡 n) : M → Type _))
    (n := (⊤ : ℕ∞)) x v
  let W := fun y => mfderiv (𝓡 n) (𝓡 d) f y (Y y)
  have h₁ : Continuous (fun y => G.inner y (Y y) (Y y) / 2) :=
    (inner_along G (f := id) (v := Y) (w := Y) Y.contMDiff.continuous
      Y.contMDiff.continuous).div_const _
  have hc := (hf.continuous_tangentMap (by simp)).comp Y.contMDiff.continuous
  have h₂ : Continuous (fun y => H.inner (f y) (W y) (W y)) :=
    inner_along H (f := f) (v := W) (w := W) hc hc
  have h : G.inner x (Y x) (Y x) / 2 < H.inner (f x) (W x) (W x) := by
    unfold W
    rw [hy]
    exact hv
  filter_upwards [(isOpen_lt h₁ h₂).mem_nhds h] with y hy'
  exact ⟨Y y,hy'⟩

end Paper
end AncientKRF
end
