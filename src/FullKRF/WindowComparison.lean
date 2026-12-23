import FullKRF.WindowBalls
import FullKRF.ReverseComparison

/-! # Every convergent window gives actual terminal charts in the sense of Definition 3.7 -/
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

variable {n : ℕ} {κ b t : ℝ}
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.TimeInterval
open DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed
open DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives
open DifferentialGeometry.Geometry.Metric.Convergence
open TopologicalSpace
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {B : WindowSequence.{u} n κ}


namespace WindowExtraction
variable (c : WindowExtraction B) [NeZero n] {ε : ℝ}

theorem comparison {σ : ℕ → ℕ} (hσ : StrictMono σ)
    (hj : Parallel.SmoothCharts (c.pulledJ ∘ σ) c.complex)
    (he : 0 < ε) (he' : ε < 1) :
    ∀ᶠ j in atTop, KahlerClose ((B.S (c.index (σ j))).metric 0) (B.J (c.index (σ j)))
      (B.point (c.index (σ j))) (c.S.metric 0) c.complex c.P.basepoint ε := by
  let r := ε⁻¹-ε/2
  have hr : 0 < ε⁻¹-ε := sub_pos.mpr (he'.trans (one_lt_inv₀ he |>.mpr he'))
  have h₁ : ε⁻¹-ε < r := by unfold r; linarith
  have h₂ : r < ε⁻¹ := by unfold r; linarith
  have hr' := hr.trans h₁
  let K := riemannianClosedBallOf (c.S.metric 0) c.P.basepoint r
  have hK : IsCompact K := c.compact_ball _
  obtain ⟨A,hA,ha⟩ := c.local_pullbacks (le_refl 0)
  have hd := inverseTolerance_pos n he
  have hJ := hj.intrinsic (c.S.metric 0) hK (half_pos hd)
  have hR := reverse_jets hA hK ⌊ε⁻¹⌋₊ hd
  have hσ' := hσ.tendsto_atTop
  filter_upwards [hσ'.eventually (c.capture hr h₁),hσ'.eventually (c.forward hr' h₂),
    hσ'.eventually (ha K hK),hσ'.eventually hR,hJ,
    hσ'.eventually (c.close le_rfl K hK (1/2) (by norm_num))] with j hi ho h hh hJ' heq
  obtain ⟨hk,U,_,hU,hs,_,hm,hk'⟩ := h
  obtain ⟨C,hball,hf⟩ := restrict_comparison (c.chart (σ j)) he hr' h₁ h₂
    (c.center _) hK heq.1 hi ho
  have hsub : (C.U : Set c.P.M) ⊆ K := by
    rw [hball]
    intro z hz
    exact le_of_lt (show riemannianEDistOf (c.S.metric 0) c.P.basepoint z < ENNReal.ofReal r from hz)
  obtain ⟨hmet,hcarry⟩ := C.tensors (A := A (σ j)) (K := c.pulledJ (σ j)) (L := B.J (c.index (σ j)))
    (c.chart (σ j)) hf (hsub.trans heq.1)
    (fun _ hz => hm _ (hU (hsub hz))) (fun _ hz => hk' _ (hU (hsub hz)))
  refine ⟨hk,c.kahler le_rfl,C.reverse,?_⟩
  apply C.reverse_error hmet hcarry
  · intro z v
    rw [hm z.val (hU (hsub z.property))]
    exact (heq.2 z.val (hsub z.property)).2 v
  · exact fun z => hJ' z.val (hsub z.property)
  · exact fun z => hh z.val (hsub z.property)

end WindowExtraction
end Paper
end AncientKRF
end
