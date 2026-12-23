import KRFRank.MassValue

/-! # Bounds for the exponential and affine tests on a minimal compact obstruction -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply
variable [ConnectedSpace M]


open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

open MeasureTheory EntropyRigidity
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure (𝓡 n) M

theorem CompactFailure.mass_slice (h : CompactFailure.{u} n) :
    ∃ (d : ℕ) (a : ℝ) (B : RicciFactor.{u} d a), 6 ≤ d ∧ d ≤ n ∧ Even d ∧
      ∃ hc : CompactSpace B.N, letI := hc
        ∃ (g : SmoothRiemannianMetric (𝓡 d) B.N) (f : C^∞⟮𝓡 d,B.N;ℝ⟯)
          (hs : StrictShrinker g B.complex f) (p q : B.N) (r : ℝ),
          FastSlice hs p q r ∧ normalizedShrinkerMass g f ≤ 1 := by
  obtain ⟨d,a,A,h6,hd,he,hc,hf,hmin,hs⟩ := h.minimal
  let : CompactSpace A.N := hc
  obtain ⟨B,hc',g,f,hg,hm,hne⟩ := mass_obstruction A.solution hf hmin hs
  let : CompactSpace B.N := hc'
  let : NeZero d := ⟨by omega⟩
  obtain ⟨p,q,r,H⟩ := hg.fast_slice hne
  exact ⟨d,a,B,h6,hd,he,hc',g,f,hg,p,q,r,H,hm⟩

namespace Soliton
variable [CompactSpace M] {m : ℕ}

omit [ConnectedSpace M] in
theorem weighted_volume (hm : n = 2*m) (hv : normalizedShrinkerMass G f ≤ 1) :
    (∫ x, Real.exp (-f x) ∂μg G) ≤ (4*Real.pi)^m := by
  let c := (m:ℝ) * Real.log (4*Real.pi)
  have hi : Integrable (fun x => Real.exp (-f x - c)) (μg G) :=
    int_of_cont G (f.contMDiff.continuous.neg.sub continuous_const).rexp
  have he : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) / 2 = m := by
    rw [finrank_euclideanSpace_fin,hm]
    push_cast
    ring
  unfold normalizedShrinkerMass at hv
  rw [he] at hv
  have hi' : (∫ x, Real.exp (-f x - c) ∂μg G) ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le)
      hi.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hv).trans_eq ENNReal.toReal_one
  have hc : Real.exp c = (4*Real.pi)^m := by
    unfold c
    rw [Real.exp_nat_mul,Real.exp_log (by positivity)]
  have heq (x) : Real.exp (-f x) = Real.exp c * Real.exp (-f x - c) := by
    rw [← Real.exp_add,show c + (-f x - c) = -f x by ring]
  simp_rw [heq,integral_const_mul,hc]
  exact (mul_le_mul_of_nonneg_left hi' (by positivity)).trans_eq (mul_one _)

omit [ConnectedSpace M] in
theorem affine_volume (hm : n = 2*m) (hv : normalizedShrinkerMass G f ≤ 1) (s : ℝ) :
    (∫ x, (1 + s - f x) ∂μg G) ≤ Real.exp s * (4*Real.pi)^m := by
  have hi : Integrable (fun x => Real.exp (-f x)) (μg G) :=
    int_of_cont G f.contMDiff.continuous.neg.rexp
  have h := mul_le_mul_of_nonneg_left (weighted_volume hm hv) (Real.exp_pos s).le
  rw [← integral_const_mul] at h
  refine le_trans (integral_mono (int_of_cont G (continuous_const.sub f.contMDiff.continuous))
    (hi.const_mul (Real.exp s)) ?_) h
  intro x
  change 1 + s - f x ≤ Real.exp s * Real.exp (-f x)
  rw [← Real.exp_add]
  linarith only [Real.add_one_le_exp (s + -f x)]

end Soliton
end AncientKRF
end
