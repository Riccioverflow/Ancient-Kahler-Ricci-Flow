import KRFRank.MixLaw
import KRFRank.UniformBalls

/-! # Passing from framed exponential balls to product coordinates -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff NNReal ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Metric.Comparison

namespace AncientKRF.TwoPlanes
open AncientKRF.Symmetry
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {hn : IsMetricNorm (I := 𝓘(ℝ,E)) g}

  {ρ : ℝ} {p q : M} {e e' : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞}
local notation "I₁" => 𝓘(ℝ,E)

open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Exponential.NormalCoordinates

theorem mix_of_framed (hr : 0 < ρ) (a : IntrinsicBallChart g hn p ρ) :
    ∃ e, MixChart hn ρ p e := by
  let L : E ≃L[ℝ] E := normalFrame g p
  let f : E ≃ₘ⟮I₁,I₁⟯ E := L.symm.toDiffeomorph
  let b : PartialDiffeomorph I₁ I₁ E M ∞ := f.toPartialDiffeomorph.trans a.hom
  have hl (v : E) : g.inner p (L v) (L v) = ‖v‖^2 := normalFrame_normSq g p v
  have hs : b.source = {v : E | g.inner p v v < ρ^2} := by
    ext v
    change (v ∈ (univ : Set E) ∧ L.symm v ∈ a.hom.source) ↔ g.inner p v v < ρ^2
    rw [a.source_eq,Metric.mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) hr.le,
      ← hl,L.apply_symm_apply]
    exact and_iff_right (mem_univ v)
  have ht : b.target = Metric.ball p ρ := by
    change a.hom.target ∩ (a.hom.symm ⁻¹' (univ : Set E)) = _
    rw [preimage_univ,inter_univ,a.target_eq,intrinsicFramedExp_image_ball,Metric.eball_ofReal]
  have hb (v : E) (hv : v ∈ b.source) : b v = expMapIntrinsic g hn p v := by
    change a.hom (L.symm v) = _
    have hw : L.symm v ∈ a.hom.source := hv.2
    rw [a.source_eq] at hw
    rw [a.hom_eq hw,intrinsicFrame_apply]
    exact congrArg (expMapIntrinsic g hn p) (L.apply_symm_apply v)
  have hz : (0 : E) ∈ b.source := by
    rw [hs,mem_ofPred_eq]; simpa using pow_pos hr 2
  have hc : b 0 = p := by
    change a.hom (L.symm 0) = _
    rw [map_zero,a.hom_eq (Metric.mem_ball_self hr),intrinsicFrame_zero]
  refine ⟨b,⟨hs,ht,hb,hz,hc,?_⟩,?_⟩
  · have ev : (b : E → M) =ᶠ[𝓝 0] (fun v : E => expMapIntrinsic g hn p v) :=
      eventually_of_mem (b.open_source.mem_nhds hz) hb
    have hu := ev.mfderiv_eq (I := I₁) (I' := I₁)
    rw [Smoothness.AtZero.mfderiv_expMapIntrinsic_at_zero g hn p] at hu
    exact hu
  intro y hy
  rw [ht] at hy
  have he : riemannianEDist I₁ p y = ENNReal.ofReal (dist y p) := by
    rw [← IsRiemannianManifold.out (I := I₁),edist_comm,edist_dist]
  obtain ⟨z,heq,hd⟩ := exists_intrinsicFramedExp_eq_of_riemannianEDist_ne_top g hn p y
    (he ▸ ENNReal.ofReal_ne_top)
  rw [he,ENNReal.toReal_ofReal dist_nonneg] at hd
  have hmem : L z ∈ b.source := by
    rw [hs,mem_ofPred_eq,hl,hd]
    exact (sq_lt_sq₀ dist_nonneg hr.le).mpr (Metric.mem_ball.mp hy)
  have hzy : b (L z) = y := by rw [hb _ hmem]; exact (intrinsicFrame_apply g hn p z).symm.trans heq
  have hi : b.symm y = L z := by rw [← hzy]; exact b.left_inv hmem
  exact (congrArg (fun w : E => g.inner p w w) hi).trans
    ((hl z).trans (congrArg (fun t : ℝ => t^2) hd))

end AncientKRF.TwoPlanes
end
