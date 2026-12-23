import KRFRank.NablaCriterion
import KRFRank.ScaledRicci
import DifferentialGeometry.Geometry.Comparison.BonnetMyers.Compactness
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness

/-! # Parallel curvature and positive Ricci at one point imply compactness -/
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
open Filter
open scoped Topology
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}


namespace Symmetry
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable [NeZero n] {g : SmoothRiemannianMetric (𝓡 n) M}


open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Comparison.BonnetMyers

omit [ConnectedSpace M] [SigmaCompactSpace M] in
theorem ParallelRadial.lower (h : ParallelRadial g) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ,ℝ) I₁ (2 : ℕ∞) γ)
    {a : ℝ} (hl : Slope.Lower g (γ 1) a) : Slope.Lower g (γ 0) a := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  intro v
  obtain ⟨V,hv,dV,pV⟩ := Construction.exists_parallel_transport_on_Icc
    g γ (N := 2) le_rfl hγ zero_lt_one v
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  obtain ⟨e,he⟩ := Tensor0S.Coordinates.exists_orthonormal_basis g (γ 0)
  obtain ⟨Z,_,dZ,pZ,hZ⟩ := exists_parallel_orthonormal_frame_of_contMDiff g γ
    (N := 2) le_rfl hγ zero_lt_one e he
  have hi := Construction.parallel_transport_preserves_inner_product g γ
    (N := 2) le_rfl hγ V V dV dV pV pV 1 h₁
  have hr : ricciTensor g (γ 1) (V 1) (V 1) = ricciTensor g (γ 0) (V 0) (V 0) := by
    rw [ricciTensor_eq_orthonormal_trace g _ _ _ (fun i => Z i 1) (hZ 1 h₁),
      ricciTensor_eq_orthonormal_trace g _ _ _ (fun i => Z i 0) (hZ 0 h₀)]
    apply Finset.sum_congr rfl
    intro i _
    rw [g.symm (γ 1),g.symm (γ 0)]
    exact h γ hγ (Z i) (Z i) V (dZ i) (dZ i) dV (pZ i) (pZ i) pV 1 h₁
  have H := hl (V 1)
  rw [hi,hr,hv] at H
  exact H

theorem ParallelRadial.uniform (h : ParallelRadial g) (hc : RiemannianMetricComplete g)
    {x : M} {a : ℝ} (hl : Slope.Lower g x a) (y : M) : Slope.Lower g y a := by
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
  rw [← h₀]
  apply h.lower ((Intrinsic.Geodesic.intrinsicGeodesic_contMDiff g hE y v).of_le (by decide))
  change Slope.Lower g (γ 1) a
  rwa [h₁]

theorem ParallelRadial.compact (h : ParallelRadial g) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ n) (x : M) (hr : ∀ v : TangentSpace I₁ x, v ≠ 0 → 0 < ricciTensor g x v v) :
    CompactSpace M := by
  let : IsManifold I₁ 1 M := IsManifold.of_le (I := I₁) (n := ∞) (by decide)
  let : T2Space (TangentBundle I₁ M) := inferInstance
  obtain ⟨a,ha,hu⟩ := LinearLimit.dominates (V := En) (g := fun _ => Backward.form g x)
    (G := Backward.form g x) (r := fun _ => AtInfinity.ricForm g x)
    (R := AtInfinity.ricForm g x) (fun _ _ => tendsto_const_nhds)
    (fun _ _ => tendsto_const_nhds) hr
  have hL : Slope.Lower g x a := hu.exists.choose_spec
  have hd : 2 ≤ Module.finrank ℝ En := by simpa using hn
  have hd' : 0 < (Module.finrank ℝ En : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < Module.finrank ℝ En from hd))
  apply bonnet_myers_compactSpace_of_complete_metric g hc hd (div_pos ha hd')
  rw [mul_div_cancel₀ _ hd'.ne']
  exact h.uniform hc hL

end Symmetry
end AncientKRF
end
