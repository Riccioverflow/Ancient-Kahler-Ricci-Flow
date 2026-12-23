import KRFRank.ChartMass
import KRFRank.SolitonConcentration
import KRFRank.IsolatedProduct

/-! # Local integral at a critical point of two nonzero weights -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {D : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞}

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure I₄ M
variable {φ : ℝ → ℝ}

variable [CompactSpace M]

attribute [local instance] euMeas euBorel

theorem chart_change (hs : gradientRicciSoliton g f 1) (hn : hamiltonNormalized g f 1)
    (hk : IsKahler g J) (hb : ∀ x, BKAt g J x) (hφ : ContDiff ℝ ∞ φ)
    {s : Set Eu} (hD : s ⊆ D.source) (hm : MeasurableSet s)
    (he : ∀ z ∈ s, gradSq g f (D z) = ‖z‖^2) {ε : ℝ} (hε : 0 < ε) :
    (∫ x in D '' s, localTerm φ ε g f x ∂μg g) =
    ∫ z in s, radial ε z * (paramDensity g D z * numerator φ ε g f (D z))
      ∂Chart.modelHaar (E := Eu) := by
  have hi := (localization hs hn hk finrank_euclideanSpace_fin hb hφ hε).1
  have hu : InjOn D s := D.toOpenPartialHomeomorph.injOn.mono hD
  rw [DifferentialGeometry.Analysis.Measure.Parametric.integral_image_eq_integral_paramDensity_smul
    g D.open_source hm hD (D.contMDiffOn_toFun.of_le (by simp)) hu (localTerm φ ε g f)
    hi.aestronglyMeasurable.restrict]
  refine setIntegral_congr_fun hm ?_
  intro z hz
  dsimp only
  rw [smul_eq_mul,localTerm_radial hn φ hε (he z hz),mul_left_comm]

theorem WeightFrame.local_contribution (hw : WeightFrame g p e a b)
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : gradientRicciSoliton g f 1)
    (hn : hamiltonNormalized g f 1) (hk : IsKahler g J) (hbk : ∀ x, BKAt g J x)
    (hp : gradFun g f p = 0) (hφ : ContDiff ℝ ∞ φ) {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ V ∧
      Tendsto (fun ε => ∫ x in U, localTerm φ ε g f x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 (residueMass * (φ (f p) / (a * b)))) := by
  obtain ⟨D,hD⟩ := hw.gradient_chart hs hp ha hb
  have ht : Tendsto D (𝓝 (0:Eu)) (𝓝 p) := by
    have h := (D.contMDiffOn_toFun.contMDiffAt
      (D.open_source.mem_nhds hD.zero)).continuousAt.tendsto
    rw [hD.center] at h
    exact h
  have hx : ∀ᶠ z in 𝓝 (0:Eu), z ∈ D.source ∧ D z ∈ V ∧ gradSq g f (D z) = ‖z‖^2 :=
    (show ∀ᶠ z in 𝓝 (0:Eu), z ∈ D.source from D.open_source.mem_nhds hD.zero).and
      ((show ∀ᶠ z in 𝓝 (0:Eu), D z ∈ V from ht hV).and hD.square)
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hx
  have hsub : Metric.closedBall (0:Eu) r ⊆ D.source := fun _ h => (hr' h).1
  have hs' := Metric.ball_subset_closedBall.trans hsub
  refine ⟨D '' Metric.ball 0 r,
    D.toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball hs',
    ⟨0,Metric.mem_ball_self hr,hD.center⟩,image_subset_iff.mpr (fun _ h =>
      (hr' (Metric.ball_subset_closedBall h)).2.1),?_⟩
  refine (hD.limit hw ha hb hn hp hφ (isCompact_closedBall _ r)
    Metric.ball_subset_closedBall hsub Metric.isOpen_ball.measurableSet
    (Metric.ball_mem_nhds _ hr)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (chart_change hs hn hk hbk hφ hs' Metric.isOpen_ball.measurableSet
    (fun _ h => (hr' (Metric.ball_subset_closedBall h)).2.2) (show 0 < ε from hε)).symm

end AncientKRF.Soliton
end
