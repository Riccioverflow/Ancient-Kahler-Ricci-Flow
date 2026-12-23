import KRFRank.SolitonResidue

/-! # A global integral identity with a regularization parameter -/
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

variable [CompactSpace M]

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem green_block (g : SmoothRiemannianMetric I M) (f : C^∞⟮I,M;ℝ⟯)
    {v : M → ℝ} (hv : Smooth v) :
    Integrable (fun x => v x * ΔG g f x + pairing g v f x) (μg g) ∧
    (∫ x, v x * ΔG g f x + pairing g v f x ∂μg g) = 0 := by
  have hi : Integrable (fun x => v x * ΔG g f x) (μg g) :=
    int_of_cont g (hv.continuous.mul (Δ_g_contMDiff g f).continuous)
  have hj := pairing_int g hv f.contMDiff
  have he : (∫ x, pairing g v f x ∂μg g) = - ∫ x, v x * ΔG g f x ∂μg g :=
    pairing_green g hv f.contMDiff
  exact ⟨hi.add hj, by rw [integral_add hi hj,he,add_neg_cancel]⟩

theorem residue_integral (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hd : Module.finrank ℝ E = 4) (hb : ∀ x, BKAt g J x)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (residueIntegrand φ ε g f) (μg g) ∧
    (∫ x, residueIntegrand φ ε g f x ∂μg g) = 0 := by
  let R : C^∞⟮I,M;ℝ⟯ := ⟨metricScalarAt g,metricScalar_smooth g⟩
  let A := coeffA φ ε f R
  let B := coeffB φ ε f R
  have ha : Smooth A := fun x =>
    ((Along.start g f x f.contMDiff).coeffA_derivative
      (Along.start g f x (metricScalar_smooth g)) (denominator hn hε) hφ).smooth x
  have hb' : Smooth B := fun x =>
    ((Along.start g f x f.contMDiff).coeffB_derivative
      (Along.start g f x (metricScalar_smooth g)) (denominator hn hε) hφ).smooth x
  have he : residueIntegrand φ ε g f = fun x =>
      A x * ΔG g f x + pairing g A f x - (B x * ΔG g R x + pairing g B R x) :=
    funext fun x => (residue_pointwise hs hn hk hd x (hb x) hφ hε).symm
  obtain ⟨h₁,ha₀⟩ := green_block g f ha
  obtain ⟨h₂,hb₀⟩ := green_block g R hb'
  rw [he]
  exact ⟨h₁.sub h₂,by rw [integral_sub h₁ h₂,ha₀,hb₀,sub_zero]⟩

end AncientKRF.Soliton
end
