import KRFRank.SolitonCoefficients
import KRFRank.SolitonLaplacian

/-! # Regularized divergence identity in real dimension four -/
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
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {f : C^∞⟮I, M; ℝ⟯}
local notation "dimR" => (Module.finrank ℝ E : ℝ)

open TwoPlanes
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
variable {J : TangentJ I M}

def residueIntegrand (φ : ℝ → ℝ) (ε : ℝ) (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (x : M) : ℝ :=
  let q := pole ε f (metricScalarAt g) x
  deriv (deriv φ) (f x) * (f x - metricScalarAt g x) * q +
    ε * deriv φ (f x) * (2 - metricScalarAt g x) * q^2 -
    ε * φ (f x) * hessianProduct g x * q^3

theorem residue_algebra (p p' p'' r w c z ε : ℝ) (hn : w + ε ≠ 0) :
    let q := (w+ε)⁻¹
    let y := (1-r)*w + r*c - z/2*w
    (p'*q - (1-r)*(p*(q*q))) * (2-r) + dA p p' p'' r q w c -
      (p*(q*q)*(z - (1-r)*(2-r) + c) + dB p p' q c y) =
    p'' * w * q + ε*p'*(2-r)*q^2 - ε*p*z*q^3 := by
  dsimp only [dA,dB]
  field_simp
  ring

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
theorem denominator (hn : hamiltonNormalized g f 1) {ε : ℝ} (hε : 0 < ε) (x : M) :
    f x - metricScalarAt g x + ε ≠ 0 := by
  have he := hn x
  change metricScalarAt g x + gradSq g f x = 1 * f x at he
  exact ne_of_gt (by linarith only [he,hε,gradSq_nonneg g f x])

theorem residue_pointwise (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4) (x : M) (hb : BKAt g J x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {ε : ℝ} (hε : 0 < ε) :
    let A := coeffA φ ε f (metricScalarAt g)
    let B := coeffB φ ε f (metricScalarAt g)
    A x * ΔG g f x + pairing g A f x -
      (B x * ΔG g ⟨metricScalarAt g,metricScalar_smooth g⟩ x +
        pairing g B (metricScalarAt g) x) = residueIntegrand φ ε g f x := by
  let R := metricScalarAt g
  have hff : pairing g f f x = f x - metricScalarAt g x := by
    have he := hn x
    change metricScalarAt g x + pairing g f f x = 1 * f x at he
    linarith only [he]
  have hf (v : M → ℝ) := Along.start g v x f.contMDiff
  have hr (v : M → ℝ) := Along.start g v x (metricScalar_smooth g)
  have ha := ((hf f).coeffA_derivative (hr f) (denominator hn hε) hφ).pair
  have hb' := ((hf R).coeffB_derivative (hr R) (denominator hn hε) hφ).pair
  unfold R at hb'
  rw [hff,pairing_symm g (metricScalarAt g) f] at ha
  rw [scalar_gradient_square hs hn hk hd x hb] at hb'
  dsimp only
  rw [ha,hb',potential_lap hs hd,scalar_lap hs]
  exact residue_algebra (φ (f x)) (deriv φ (f x)) (deriv (deriv φ) (f x))
    (metricScalarAt g x) (f x - metricScalarAt g x) (pairing g f (metricScalarAt g) x)
    (hessianProduct g x) ε (denominator hn hε x)

end AncientKRF.Soliton
end
