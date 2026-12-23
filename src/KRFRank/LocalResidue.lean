import KRFRank.LocalizationMass

/-! # Local contribution of an isolated critical point in even real dimension -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton.Localization
open EntropyRigidity TwoPlanes

variable {n : ℕ}
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "Iₙ" => 𝓡 n

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 n) M} {J : TangentJ (𝓡 n) M}
  {f : C^∞⟮𝓡 n,M;ℝ⟯} {p : M} {d : Fin n → ℝ}
  {e : Module.Basis (Fin n) ℝ (TangentSpace (𝓡 n) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {D : PartialDiffeomorph (𝓡 n) (𝓡 n) (EuclideanSpace ℝ (Fin n)) M ∞}

open DifferentialGeometry.Analysis.Multilinear.Coordinates
open DifferentialGeometry.Analysis.Integration.Measure
open DifferentialGeometry.Analysis.Integration.Measure.Parametric
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
attribute [local instance] TwoPlanes.primitiveMeas TwoPlanes.primitiveBorel
local notation "μg" => riemannianVolumeMeasure Iₙ M
variable {φ : ℝ → ℝ}

variable [CompactSpace M]

attribute [local instance] euMeas euBorel


variable {m : ℕ}

theorem chart_change (hφ : ContDiff ℝ ∞ φ)
    {s : Set Eu} (hD : s ⊆ D.source) (hm : MeasurableSet s)
    (he : ∀ z ∈ s, gradSq g f (D z) = ‖z‖^2) {ε : ℝ} (hε : 0 < ε) :
    (∫ x in D '' s, Newton.residue g f φ m ε x ∂μg g) =
    ∫ z in s, radial m ε z * (paramDensity g D z * (φ (f (D z)) * Newton.coeff g (D z) m))
      ∂Chart.modelHaar (E := Eu) := by
  have hi := Newton.residue_integrable (g := g) (f := f) hφ hε m
  have hu : InjOn D s := D.toOpenPartialHomeomorph.injOn.mono hD
  rw [DifferentialGeometry.Analysis.Measure.Parametric.integral_image_eq_integral_paramDensity_smul
    g D.open_source hm hD (D.contMDiffOn_toFun.of_le (by simp)) hu (Newton.residue g f φ m ε)
    hi.aestronglyMeasurable.restrict]
  refine setIntegral_congr_fun hm ?_
  intro z hz
  dsimp only
  rw [smul_eq_mul,Newton.residue,he z hz,radial]
  ring

theorem local_contribution [NeZero n] (ho : ∀ i j, g.inner p (e i) (e j) = if i = j then 1 else 0)
    (hw : ∀ i, Weight g p (e i) (d i)) (hs : gradientRicciSoliton g f 1)
    (hk : IsKahler g J) (hd : n = 2*m) (hn : ∀ v, Weight g p v 0 → v = 0)
    (hp : gradFun g f p = 0) (hφ : ContDiff ℝ ∞ φ) {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ V ∧
      Tendsto (fun ε => ∫ x in U, Newton.residue g f φ m ε x ∂μg g)
        (𝓝[>] (0:ℝ)) (𝓝 (mass n m * (φ (f p) / Newton.coeff g p m))) := by
  obtain ⟨D,hD⟩ := gradient_chart ho hw hs hp hn
  have hn' : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ hi =>
    e.ne_zero i (hn _ (by rw [← hi]; exact hw i))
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
  refine (hD.limit ho hw hk hd hn' hφ (isCompact_closedBall _ r)
    Metric.ball_subset_closedBall hsub Metric.isOpen_ball.measurableSet
    (Metric.ball_mem_nhds _ hr)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (chart_change hφ hs' Metric.isOpen_ball.measurableSet
    (fun _ h => (hr' (Metric.ball_subset_closedBall h)).2.2) (show 0 < ε from hε)).symm

end AncientKRF.Soliton.Localization
end
