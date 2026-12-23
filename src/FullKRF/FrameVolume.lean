import FullKRF.PowerAlong
import FullKRF.UnitaryBasis
import FullKRF.GradientTest

/-! # Normal frames and stationary first jets of the complex volume form -/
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
attribute [local instance] localTwo localOne


variable {l : ℕ} {x : M}

def volumeFrame (G : SmoothRiemannianMetric (𝓡 n) M) (J : TangentJ (𝓡 n) M)
    (U : Slot l → SmoothField (𝓡 n) M) (x : M) :=
  power (form G J x) l (fun i => U i x)

theorem volumeFrame_smooth (k : IsKahler G J) (U : Slot l → SmoothField (𝓡 n) M) :
    ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (volumeFrame G J U) :=
  smooth_power_along (f := id) (u := fun i z => U i z)
    (fun i => (U i).contMDiff) k contMDiff_id

theorem volumeFrame_stationary (k : IsKahler G J) (U : Slot l → SmoothField (𝓡 n) M)
    (hU : ∀ i, leviCivitaConnection G (U i) x = 0) (a : TangentSpace (𝓡 n) x) :
    mvfderiv (𝓡 n) (volumeFrame G J U) x a = 0 := by
  have he := deriv_power_along (f := id) (u := fun i z => U i z)
    (fun i => (U i).contMDiff) k contMDiff_id a
  refine he.trans ?_
  unfold variation
  apply Finset.sum_eq_zero
  intro i _
  have hz : alongD G (𝓡 n) id (fun z => U i z) x a = 0 :=
    (alongD_section G contMDiff_id (U i) a).trans (by rw [id_eq,hU]; rfl)
  exact (congrArg (fun v => power (form G J x) l (Function.update (fun j => U j x) i v)) hz).trans
    (AlternatingMap.map_update_zero _ _ _)

theorem normal_frame (k : IsKahler G J) (hd : 2*l = n) (x : M) :
    ∃ U : Slot l → SmoothField (𝓡 n) M, Unitary G J x (fun i => U i x) ∧
      volumeFrame G J U x = 1 ∧ ∀ i, leviCivitaConnection G (U i) x = 0 := by
  obtain ⟨b,hb,hv⟩ := form_power_frame k x hd
  choose U hU hz using fun i => TensorNabla.exists_cov_zero_at (leviCivitaConnection G) x (b i)
  have he : (fun i => U i x) = ⇑b := funext hU
  exact ⟨U,he.symm ▸ hb,by unfold volumeFrame; rw [he,hv],hz⟩

end FormPower

end Paper
end AncientKRF
end
