import KRFRank.PairCalculus

/-! # Smooth test coefficients for the potential and the scalar curvature -/
noncomputable section
open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.Analysis.Sobolev.Intrinsic.Lp

namespace AncientKRF.Soliton
open EntropyRigidity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

def pole (ε : ℝ) (w r : M → ℝ) (y : M) : ℝ := (w y - r y + ε)⁻¹

def coeffB (φ : ℝ → ℝ) (ε : ℝ) (w r : M → ℝ) (y : M) : ℝ :=
  φ (w y) * (pole ε w r y * pole ε w r y)

def coeffA (φ : ℝ → ℝ) (ε : ℝ) (w r : M → ℝ) (y : M) : ℝ :=
  deriv φ (w y) * pole ε w r y - (1 - r y) * coeffB φ ε w r y

def dB (p p' q s t : ℝ) := p' * s * q^2 - 2 * p * q^3 * (s-t)

def dA (p p' p'' r q s t : ℝ) :=
  p'' * s * q - p' * q^2 * (s-t) + t * p * q^2 - (1-r) * dB p p' q s t

variable {v w r : M → ℝ} {x : M} {s t ε : ℝ} {φ : ℝ → ℝ}

theorem Along.pole_derivative (hw : Along g v x w s) (hr : Along g v x r t)
    (hn : ∀ y, w y - r y + ε ≠ 0) :
    Along g v x (pole ε w r) (-(pole ε w r x)^2 * (s-t)) := by
  have h := ((hw.sub hr).add (Along.const g v x ε)).inv hn
  rw [add_zero] at h
  exact h

theorem Along.coeffB_derivative (hw : Along g v x w s) (hr : Along g v x r t)
    (hn : ∀ y, w y - r y + ε ≠ 0) (hφ : ContDiff ℝ ∞ φ) :
    Along g v x (coeffB φ ε w r)
      (dB (φ (w x)) (deriv φ (w x)) (pole ε w r x) s t) := by
  have hq := hw.pole_derivative hr hn
  have h := (hw.comp hφ).mul (hq.mul hq)
  refine ⟨h.smooth,h.pair.trans ?_⟩
  unfold dB
  ring

theorem Along.coeffA_derivative (hw : Along g v x w s) (hr : Along g v x r t)
    (hn : ∀ y, w y - r y + ε ≠ 0) (hφ : ContDiff ℝ ∞ φ) :
    Along g v x (coeffA φ ε w r)
      (dA (φ (w x)) (deriv φ (w x)) (deriv (deriv φ) (w x)) (r x) (pole ε w r x) s t) := by
  have hφ' : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h := ((hw.comp hφ').mul (hw.pole_derivative hr hn)).sub
    (((Along.const g v x 1).sub hr).mul (hw.coeffB_derivative hr hn hφ))
  refine ⟨h.smooth,h.pair.trans ?_⟩
  unfold dA coeffB
  ring

end AncientKRF.Soliton
end
