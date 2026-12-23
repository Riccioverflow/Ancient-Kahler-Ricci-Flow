import FullKRF.RealFiberDistance
import DifferentialGeometry.Geometry.Metric.Path.Variation
import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace

/-! # Intrinsic length distance in the fibers of the orbifold projection -/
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

private theorem intrinsic_contract {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (hf : ∀ a b, edist (f a) (f b) ≤ edist a b) (x y : X) :
    Metric.intrinsicEDist (f x) (f y) ≤ Metric.intrinsicEDist x y := by
  have hl : LipschitzWith 1 f := by
    intro a b
    simpa only [ENNReal.coe_one,one_mul] using hf a b
  apply le_iInf
  intro γ
  refine (Metric.intrinsicEDist_le_curve_variation (hl.continuous.comp γ.continuous)
    (congrArg f γ.source) (congrArg f γ.target)).trans ?_
  unfold eVariationOn
  apply iSup_mono
  intro j
  exact Finset.sum_le_sum fun _ _ => hf _ _

/-- Remark 2.8 with the intrinsic length distance. The paths in the infimum
are paths in the fiber, including over singular points of the base. -/
theorem remark_2_8_intrinsic (P : RealPresentation G) (v : P.Base)
    (x y : ↥(P.bundleMap ⁻¹' {v})) :
    let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
    let _ := inducedEMetricSpace G
    Metric.intrinsicEDist x y ≤ ENNReal.ofReal (Real.sqrt (2*((n:ℝ)-1)) * Real.pi) := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
  let := inducedEMetricSpace G
  obtain ⟨z,hz⟩ := Atlas.pr_surj P.baseAction v
  let f : P.N.X → ↥(P.bundleMap ⁻¹' {v}) :=
    fun a => ⟨P.projection (a,z),(P.commutes (a,z)).trans hz⟩
  have hs : Function.Surjective f := by
    intro w
    have hw : w.val ∈ P.bundleMap ⁻¹' {P.pr z} := Eq.trans w.property hz.symm
    rw [P.fiber] at hw
    obtain ⟨a,ha⟩ := hw
    exact ⟨a,Subtype.ext ha⟩
  obtain ⟨a,rfl⟩ := hs x
  obtain ⟨b,rfl⟩ := hs y
  let := inducedMetricSpace P.N.g
  let : RiemannianBundle (fun x : P.N.X => TangentSpace (𝓡 P.k) x) := ⟨P.N.g.toRiemannianMetric⟩
  let : IsRiemannianManifold (𝓡 P.k) P.N.X := ⟨fun _ _ => rfl⟩
  have hf (i j : P.N.X) : edist (f i) (f j) ≤ edist i j := by
    have h := P.projection_le (i,z) (j,z)
    rw [RealFactor.bar,riemannianEDistOf_prod_left] at h
    exact h
  refine (intrinsic_contract f hf a b).trans ?_
  rw [Manifold.intrinsicEDist_eq_riemannianEDist (I := 𝓡 P.k)]
  apply (P.N.diameter a b).trans
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ Real.pi_pos.le
  apply Real.sqrt_le_sqrt
  have hkn : (P.k:ℝ) ≤ n := by exact_mod_cast (show P.k ≤ n by have := P.dim; omega)
  linarith

end Paper
end AncientKRF
end
