import KRFRank.EntropyUpper
import KRFRank.NormalizedVariation

/-! # The entropy upper bound is constant along the normalized surface flow -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


open TwoPlanes

open EntropyRigidity
open DifferentialGeometry.Analysis.Sobolev.Intrinsic
open DifferentialGeometry.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Operator

variable [CompactSpace M] {T : ℝ}


omit [ConnectedSpace M] in
theorem AncientFlow.mu_mono (F : AncientFlow (𝓡 n) M) (hd : 0 < n) (hT : 0 < T)
    {s t : ℝ} (hs : s ≤ t) (ht : t < 0) :
    muSmooth (F.S.metric s) (T-s) ≤ muSmooth (F.S.metric t) (T-t) := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨by simpa using hd.ne'⟩
  have h := muSmooth_monotone_of_ricci_flow F.S F.onPast hs
    (fun _ hx => show _ < (0:ℝ) from hx.2.trans_lt ht) (show 0 < T-t by linarith)
  rwa [sub_add_cancel] at h

theorem TwoPlanes.NormalizedSurface.mean {t : ℝ} (hn : NormalizedSurface F J T)
    (hk : F.Kahler J) (hd : n = 4) (ht : t ≤ 0) :
    meanScalarCurvature (F.S.metric t) = 2/(T-t) := by
  obtain ⟨f,hf⟩ := (hn.2 t ht).2.2
  exact hf.mean (hk t ht) (by simpa using hd)

theorem TwoPlanes.NormalizedSurface.ceiling_eq (hn : NormalizedSurface F J T)
    (h : F.KappaSolution J κ) (hd : n = 4) {t : ℝ} (ht : t ≤ 0) :
    ceiling (F.S.metric t) (T-t) =
      Real.log (integratedDensity F 0 / 2) - 2 * Real.log (4 * Real.pi) - 2 := by
  have hc := h.integrated_density_pos_four hd le_rfl
  have h₁ : 0 < T-t := sub_pos.mpr (lt_of_le_of_lt ht hn.1)
  have hd' : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = 4 := by simpa using hd
  rw [ceiling,hn.mean h.kahler hd ht,← volume_area,(hn.2 t ht).1,shift,hd',
    Real.log_mul (by positivity) (pow_pos h₁ 2).ne',Real.log_pow,
    Real.log_mul (by positivity) h₁.ne',show (T-t)*(2/(T-t)) = 2 by field_simp]
  push_cast
  ring

theorem TwoPlanes.NormalizedSurface.ceiling_constant (hn : NormalizedSurface F J T)
    (h : F.KappaSolution J κ) (hd : n = 4) {t : ℝ} (ht : t ≤ 0) :
    ceiling (F.S.metric t) (T-t) = ceiling (F.S.metric 0) T := by
  exact (hn.ceiling_eq h hd ht).trans (by simpa using (hn.ceiling_eq h hd le_rfl).symm)

end AncientKRF
end
