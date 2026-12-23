import KRFRank.SolitonMoment

/-! # The one-dimensional integral identity for the soliton potential -/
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
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {g : SmoothRiemannianMetric I M} {τ : ℝ}

attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I M
local notation "Smooth" => ContMDiff I 𝓘(ℝ,ℝ) ∞

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false


variable {f : C^∞⟮I, M; ℝ⟯}
local notation "dimR" => (Module.finrank ℝ E : ℝ)

theorem moment_identity (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    (∫ x, φ (f x) * (f x - dimR/2) ∂μg g) =
      ∫ x, (φ (f x) + deriv φ (f x)) * gradSq g f x ∂μg g := by
  have hsm : Smooth (fun x => φ (f x)) := hφ.contMDiff.comp f.contMDiff
  have hi : Integrable (fun x => φ (f x) * gradSq g f x) (μg g) :=
    int_of_cont g (hsm.continuous.mul (gradSq_cont g f.contMDiff))
  have hj : Integrable (fun x => φ (f x) * ΔG g f x) (μg g) :=
    int_of_cont g (hsm.continuous.mul (Δ_g_contMDiff g f).continuous)
  have he (x : M) : (φ (f x) + deriv φ (f x)) * gradSq g f x =
      φ (f x) * gradSq g f x + pairing g (fun y => φ (f y)) f x := by
    rw [add_mul,pairing,gradientFun_comp g
      (hφ.differentiable (by simp) (f x)) (f.contMDiff.mdifferentiable (by simp) x)]
    simp only [map_smul,smul_apply,smul_eq_mul,gradSq]
  have hg : (∫ x, pairing g (fun y => φ (f y)) f x ∂μg g) =
      - ∫ x, φ (f x) * ΔG g f x ∂μg g := pairing_green g hsm f.contMDiff
  simp_rw [he,centered hs hn,mul_sub]
  rw [integral_add hi (pairing_int g hsm f.contMDiff),
    hg,integral_sub hi hj,sub_eq_add_neg]

theorem weighted_center (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1) :
    (∫ x, Real.exp (-f x) * (f x - dimR/2) ∂μg g) = 0 := by
  have hd (r : ℝ) : deriv (fun z : ℝ => Real.exp (-z)) r = - Real.exp (-r) := by
    simpa using ((hasDerivAt_id' r).neg.exp).deriv
  rw [moment_identity hs hn (φ := fun z => Real.exp (-z)) (by fun_prop)]
  simp_rw [hd,add_neg_cancel,zero_mul,integral_zero]

end AncientKRF.Soliton
end
