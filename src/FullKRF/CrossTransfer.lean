import FullKRF.CrossNormal

/-! # The local metric isometry realizing a prescribed tangent match -/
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

namespace AncientKRF.Paper.Cross
open AncientKRF.Symmetry
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [CompleteSpace E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [SigmaCompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,E) M)]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {hn : IsMetricNorm (I := 𝓘(ℝ,E)) g}
  {N : Type*} [MetricSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ,E) ∞ N] [SigmaCompactSpace N] [T2Space (TangentBundle 𝓘(ℝ,E) N)]
  [RiemannianBundle (fun x : N => TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) N] [CompleteSpace N]
  [IsContinuousRiemannianBundle E (fun x : N => TangentSpace 𝓘(ℝ,E) x)]
  {k : SmoothRiemannianMetric 𝓘(ℝ,E) N} {hk : IsMetricNorm (I := 𝓘(ℝ,E)) k}
  {ρ : ℝ} {p : M} {q : N} {e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞}
  {e' : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E N ∞}
local notation "I₁" => 𝓘(ℝ,E)

variable {L : E ≃L[ℝ] E}


def transfer (e : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E M ∞)
    (e' : PartialDiffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) E N ∞) (L : E ≃L[ℝ] E) (x : M) :=
  e' (L (e.symm x))

omit [CompleteSpace E] [T2Space (TangentBundle 𝓘(ℝ,E) M)] [T2Space (TangentBundle 𝓘(ℝ,E) N)] in
theorem local_move (he : Normal hn ρ p e) (hf : Normal hk ρ q e')
    (h : Matches g k p q L) {x : M} (hx : x ∈ e.target) :
    IsLocalDiffeomorphAt I₁ I₁ ∞ (transfer e e' L) x := by
  have a := PartialDiffeomorph.isLocalDiffeomorphAt I₁ I₁ ∞ e.symm hx
  have b : IsLocalDiffeomorphAt I₁ I₁ ∞ L (e.symm x) := L.toDiffeomorph.isLocalDiffeomorph _
  have c := PartialDiffeomorph.isLocalDiffeomorphAt I₁ I₁ ∞ e' (normal_map he hf h (e.map_target hx))
  exact (a.comp I₁ E b).comp I₁ N c

omit [CompleteSpace E] [T2Space (TangentBundle 𝓘(ℝ,E) M)] [T2Space (TangentBundle 𝓘(ℝ,E) N)] in
theorem move_deriv (he : Normal hn ρ p e) (hf : Normal hk ρ q e')
    (h : Matches g k p q L) {u : E} (hu : u ∈ e.source) (v : E) :
    (mfderiv I₁ I₁ (transfer e e' L) (e u) (mfderiv I₁ I₁ e u v) : E) =
      mfderiv I₁ I₁ e' (L u) (L v) := by
  have ha := local_move he hf h (e.map_source hu)
  have eq : transfer e e' L ∘ e =ᶠ[𝓝 u] (e' : E → N) ∘ L := by
    filter_upwards [e.open_source.mem_nhds hu] with w hw
    exact congrArg (fun z : E => e' (L z)) (e.left_inv hw)
  have hd : (mfderiv I₁ I₁ (transfer e e' L ∘ e) u : E →L[ℝ] E) =
      mfderiv I₁ I₁ ((e' : E → N) ∘ L) u := eq.mfderiv_eq
  have hh := DFunLike.congr_fun hd v
  erw [mfderiv_comp_apply u (ha.mdifferentiableAt (by decide))
      (e.mdifferentiableAt (by decide) hu),
    mfderiv_comp_apply u (e'.mdifferentiableAt (by decide) (normal_map he hf h hu))
      L.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,L.fderiv] at hh
  exact hh

omit [CompleteSpace E] [T2Space (TangentBundle 𝓘(ℝ,E) M)] [T2Space (TangentBundle 𝓘(ℝ,E) N)] in
theorem move_center (he : Normal hn ρ p e) (hf : Normal hk ρ q e')
    (h : Matches g k p q L) :
    transfer e e' L p = q ∧ (mfderiv I₁ I₁ (transfer e e' L) p : E →L[ℝ] E) = L.toContinuousLinearMap := by
  constructor
  · unfold transfer
    rw [← he.center]
    exact (congrArg (fun z : E => e' (L z)) (e.left_inv he.origin)).trans
      ((congrArg e' (map_zero L)).trans hf.center)
  · ext v
    have hu := move_deriv he hf h he.origin v
    let D (x : M) : E →L[ℝ] E := mfderiv I₁ I₁ (transfer e e' L) x
    change D (e 0) (mfderiv I₁ I₁ e 0 v) = mfderiv I₁ I₁ e' (L 0) (L v) at hu
    rw [he.center,map_zero,he.deriv,hf.deriv] at hu
    exact hu

omit [CompleteSpace E] [T2Space (TangentBundle 𝓘(ℝ,E) M)] [T2Space (TangentBundle 𝓘(ℝ,E) N)] in
theorem move_inner (he : Normal hn ρ p e) (hf : Normal hk ρ q e')
    (hp : ParallelRadial g) (hq : ParallelRadial k) (h : Matches g k p q L) {x : M} (hx : x ∈ e.target) (v w : E) :
    g.inner x v w = k.inner (transfer e e' L x)
      (mfderiv I₁ I₁ (transfer e e' L) x v) (mfderiv I₁ I₁ (transfer e e' L) x w) := by
  obtain ⟨u,hu,rfl⟩ : ∃ u ∈ e.source, e u = x := ⟨_,e.map_target hx,e.right_inv hx⟩
  let A := (PartialDiffeomorph.isLocalDiffeomorphAt I₁ I₁ ∞ e hu).mfderivToContinuousLinearEquiv
    (by decide)
  obtain ⟨a,rfl⟩ := A.surjective v
  obtain ⟨b,rfl⟩ := A.surjective w
  have eq : transfer e e' L (e u) = e' (L u) := by
    exact congrArg (fun z : E => e' (L z)) (e.left_inv hu)
  refine (normal_inner he hf hp hq h hu a b).symm.trans ?_
  let G (y : N) (z w : E) := k.inner y z w
  have hh := congrArg G eq
  exact (congrArg₂ (G (e' (L u))) (move_deriv he hf h hu a).symm
    (move_deriv he hf h hu b).symm).trans (congrFun (congrFun hh.symm _) _)

end AncientKRF.Paper.Cross
end
