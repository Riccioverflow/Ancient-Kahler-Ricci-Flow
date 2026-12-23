import KRFRank.SectionComparison
import DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.Scalar.Barrier
import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator

/-! # Scalar heat barriers on annuli in a negative time interval -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 465000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Parabolic
open scoped Topology
variable [SigmaCompactSpace M] {F : AncientFlow I M} {t a c : ℝ}

open DifferentialGeometry.Geometry.Metric.Family
open DifferentialGeometry.Geometry.Operator.Family
open DifferentialGeometry.Analysis.TimeInterval

local notation "Iᵣ" => 𝓘(ℝ,ℝ)


def shiftedG (F : AncientFlow I M) (a : ℝ) : MetricConnectionFamily (I := I) (M := M) ℝ where
  metric q := F.S.metric (q+a)
  connection q := leviCivitaConnection (F.S.metric (q+a))
  metricCompatible _ := leviCivitaConnection_isMetricCompatible _

omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem shifted_heat (F : AncientFlow I M) (a s : ℝ) (f : M → ℝ) (z : M) :
    heatOperatorWithDrift (shiftedG F a) s (fun _ => 0) f z =
      laplacian (leviCivitaConnection (F.S.metric (s+a))) (F.S.metric (s+a)) f z := by
  rw [heatOperatorWithDrift,driftTerm,map_zero]
  exact add_zero _

omit [BoundarylessManifold I M] in
theorem annulus_test (F : AncientFlow I M) {T η : ℝ}
    (hT : 0 < T) (ht : T+a < 0) (hη : 0 < η)
    {ρ : M → ℝ} (hρ : ContMDiff I Iᵣ ∞ ρ) {r R : ℝ} (hr : r < R)
    (hK : IsCompact {x : M | r ≤ ρ x ∧ ρ x ≤ R})
    (hgrad : ∀ g : SmoothRiemannianMetric I M,
       ∀ x ∈ {x : M | r ≤ ρ x ∧ ρ x ≤ R}, gradientFun g ρ x ≠ 0) :
    let K := {x : M | r ≤ ρ x ∧ ρ x ≤ R}
    ∃ f : ℝ → M → ℝ,
      ContMDiff (𝓘(ℝ,ℝ).prod I) Iᵣ ∞ (fun p : ℝ × M => f p.1 p.2) ∧
      (∀ x ∈ K, f 0 x ≤ 0) ∧
      (∀ q ∈ Icc 0 T, ∀ x ∈ K, f q x < η) ∧
      (∀ q ∈ Icc 0 T, ∀ x ∈ K, ρ x = R → f q x ≤ 0) ∧
      (∀ x ∈ K, ρ x < R → 0 < f T x) ∧
      (∀ q ∈ Icc 0 T, ∀ x ∈ K,
        parabolicOperatorWithDrift (shiftedG F a) T (fun _ _ => 0) f q x ≤ -1 * f q x) := by
  let K := {x : M | r ≤ ρ x ∧ ρ x ≤ R}
  have hreg : Iio (0:ℝ) ⊆ (RealTimeInterval.infiniteClosed 0 0 le_rfl).regular := fun _ h => h
  have h₁ := F.onPast.smoothMetric.gradient_norm_sq_continuousOn hreg hρ
  have h₂ := F.onPast.smoothMetric.leviCivitaLaplacian_continuousOn hreg
    (uniqueDiffOn_Iio 0) hρ
  let L := fun p : ℝ × M => (p.1+a,p.2)
  have hc : Continuous L := by unfold L; fun_prop
  have hm : MapsTo L (Icc 0 T ×ˢ K) (Iio 0 ×ˢ univ) :=
    fun _ h => ⟨lt_of_le_of_lt (add_le_add_left h.1.2 _) ht,mem_univ _⟩
  have h₃ := h₁.comp hc.continuousOn hm
  have h₄ := h₂.comp hc.continuousOn hm
  have hh : ContinuousOn (fun p : ℝ × M =>
      heatOperatorWithDrift (shiftedG F a) p.1 (fun _ => 0) ρ p.2) (Icc 0 T ×ˢ K) := by
    simp only [shifted_heat]
    exact h₄
  obtain ⟨f,hf,h0,hb,ho,_,hp,he⟩ :=
    exists_annular_parabolic_subsolution (shiftedG F a) le_rfl hT le_rfl
      (fun _ _ => 0) ρ hρ hr hK h₃ (fun q _ => hgrad (F.S.metric (q+a))) hh
      (c := 1) hT hη
  exact ⟨f,hf,h0,hb,ho,hp,he⟩

end AncientKRF.TwoPlanes
end
