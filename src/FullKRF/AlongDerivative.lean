import FullKRF.SmoothAlong
import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Connector

/-! # The Levi-Civita derivative of fields along arbitrary smooth maps -/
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
namespace FormPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {f : Y → M}
  {v w : ∀ z, TangentSpace (𝓡 n) (f z)}
omit [SigmaCompactSpace M]

variable {p : Y}
local instance localTwo : IsManifold (𝓡 n) 2 M := IsManifold.of_le (n := ∞) (by decide)
local instance localOne : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := ∞) (by decide)


def alongD (G : SmoothRiemannianMetric (𝓡 n) M) (I : ModelWithCorners ℝ E H)
    (f : Y → M) (v : ∀ z, TangentSpace (𝓡 n) (f z)) (p : Y) (a : TangentSpace I p) :
    TangentSpace (𝓡 n) (f p) :=
  (leviCivitaConnection G).connector (⟨f p,v p⟩ : TangentBundle (𝓡 n) M)
    (mfderiv I (𝓡 n).tangent (fun z => (⟨f z,v z⟩ : TangentBundle (𝓡 n) M)) p a)

omit [T2Space M] in
theorem alongD_section (G : SmoothRiemannianMetric (𝓡 n) M)
    (hf : ContMDiff I (𝓡 n) ∞ f) (X : SmoothField (𝓡 n) M) (a : TangentSpace I p) :
    alongD G I f (fun z => X (f z)) p a =
      leviCivitaConnection G X (f p) (mfderiv I (𝓡 n) f p a) := by
  let L : M → TangentBundle (𝓡 n) M := T% (X : ∀ x, TangentSpace (𝓡 n) x)
  have hl : MDifferentiableAt (𝓡 n) (𝓡 n).tangent L (f p) :=
    X.contMDiff.mdifferentiable (by simp) _
  change (leviCivitaConnection G).connector (L (f p)) (mfderiv I (𝓡 n).tangent (L ∘ f) p a) = _
  rw [mfderiv_comp p hl (hf.mdifferentiable (by simp) p)]
  exact (leviCivitaConnection G).connector_mfderiv_section
    (X.contMDiff.mdifferentiable (by simp) (f p)) _

open scoped Bundle in
attribute [-instance] DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Geometry.TensorField.tangentSpaceNormedSpace in
omit [T2Space M] in
theorem Along.deriv_inner (hv : Along (n := n) I f v) (hw : Along (n := n) I f w)
    (G : SmoothRiemannianMetric (𝓡 n) M) (a : TangentSpace I p) :
    mvfderiv I (fun z => G.inner (f z) (v z) (w z)) p a =
      G.inner (f p) (alongD G I f v p a) (w p) + G.inner (f p) (v p) (alongD G I f w p a) := by
  let : Bundle.RiemannianBundle (TangentSpace (𝓡 n) : M → Type _) :=
    ⟨G.toRiemannianMetric⟩
  have h := CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 n) (M := M)
  unfold Along at hv hw
  exact h.mvfderiv_inner (b := f) (Z := v) (W := w)
    (hv.mdifferentiable (by simp) p) (hw.mdifferentiable (by simp) p) a

end FormPower

end Paper
end AncientKRF
end
