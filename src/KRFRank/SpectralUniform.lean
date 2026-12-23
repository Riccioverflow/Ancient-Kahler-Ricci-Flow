import KRFRank.SpectralCoordinates
import KRFRank.ParallelPositive

/-! # The rank of a spectral projection is constant on a connected complete manifold -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
namespace AncientKRF

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]
  {J : TangentJ (𝓡 n) M}

open TwoPlanes
open Filter
open scoped Topology

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}


namespace TwoPlanes.ParallelForm

local notation "Rk" => Module.finrank ℝ En

variable (D : ParallelForm g J) {x : M}
    {b : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → TangentSpace (𝓡 n) x}
    {ρ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ}

open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Metric.SolutionBasic

variable [NeZero n] [SigmaCompactSpace M] [ConnectedSpace M]

theorem frame_everywhere (hc : RiemannianMetricComplete g)
    {y : M} (hf : ∃ f, D.Frame y f ρ) (x : M) : ∃ f, D.Frame x f ρ := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I₁ M
  let : T3Space M := inferInstance
  let : T2Space (TangentBundle I₁ M) := inferInstance
  let : RiemannianBundle (fun x : M => TangentSpace I₁ x) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle En (fun x : M => TangentSpace I₁ x) :=
    ⟨⟨g.inner,g.contMDiff.continuous,by intro x u w; rfl⟩⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I₁ M
  let : PseudoEMetricSpace M := (EMetricSpace.ofRiemannianMetric I₁ M).toPseudoEMetricSpace
  let : CompleteSpace M := hc.complete
  have hE : IsMetricNorm (I := I₁) g := fun z w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g z w
  obtain ⟨v,hv,_⟩ := hopf_rinow_expMapIntrinsic_surjective_of_complete_metric g hc y x
  let γ := Intrinsic.Geodesic.intrinsicGeodesic g hE y v
  have h₀ : γ 0 = y := Intrinsic.Geodesic.intrinsicGeodesic_zero g hE y v
  have h₁ : γ 1 = x := hv
  have he : ∃ f, D.Frame (γ 0) f ρ := h₀.symm ▸ hf
  obtain ⟨f,hf⟩ := he
  have hγ : ContMDiff 𝓘(ℝ,ℝ) I₁ ∞ γ := Intrinsic.Geodesic.intrinsicGeodesic_contMDiff g hE y v
  obtain ⟨A,_,_,ha⟩ := D.transport_frame hγ hf
  have he' : ∃ f, D.Frame (γ 1) f ρ := ⟨_,ha 1 ⟨zero_le_one,le_rfl⟩⟩
  rwa [h₁] at he'

theorem complementary_ranks (hc : RiemannianMetricComplete g) (hf : D.Frame x b ρ)
    {i j : Fin Rk} (hi : ρ i = D.level) (hj : ρ j ≠ D.level) :
    ∃ k l : ℕ, 0 < k ∧ 0 < l ∧ D.reflection.HasRank 1 k ∧ D.reflection.HasRank (-1) l := by
  have he := D.frame_everywhere (ρ := ρ) (y := x) hc ⟨b,hf⟩
  refine ⟨_,_,?_,?_,D.rank_of_frames he (c := 1) (by norm_num),
    D.rank_of_frames he (c := -1) (by norm_num)⟩
  · exact Fintype.card_pos_iff.mpr ⟨⟨i,by simp [sign,hi]⟩⟩
  exact Fintype.card_pos_iff.mpr ⟨⟨j,by simp [sign,hj]⟩⟩

end TwoPlanes.ParallelForm
end AncientKRF
end
