import KRFRank.TangentReflection

/-! # Constancy of the length of a transverse variation field -/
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

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation

namespace TangentReflection
open FirstVariation
variable (D : TangentReflection g) {c d : ℝ}

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem transverse_speed (h : D.Parallel)
    {f : ℝ → ℝ → M} (hf : ContMDiff (𝓘(ℝ,ℝ).prod Iᵣ) I ∞ (fun z : ℝ × ℝ => f z.1 z.2))
    (hc : c * d = -1)
    (hp : ∀ s, D.reflect (f s 0) (mfderiv Iᵣ I (f s) 0 (1:ℝ)) =
      c • mfderiv Iᵣ I (f s) 0 (1:ℝ))
    (hq : D.reflect (f 0 0) (mfderiv Iᵣ I (fun s => f s 0) 0 (1:ℝ)) =
      d • mfderiv Iᵣ I (fun s => f s 0) 0 (1:ℝ)) :
    HasDerivAt (fun t => g.inner (f 0 t)
      (mfderiv Iᵣ I (fun s => f s t) 0 (1:ℝ)) (mfderiv Iᵣ I (fun s => f s t) 0 (1:ℝ))) 0 0 := by
  let U : ∀ t, TangentSpace I (f 0 t) := fun t => mfderiv Iᵣ I (fun s => f s t) 0 (1:ℝ)
  let V : ∀ s, TangentSpace I (f s 0) := fun s => mfderiv Iᵣ I (f s) 0 (1:ℝ)
  have ha : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) f :=
    hf.of_le (by decide : ((8:ℕ) : WithTop ℕ∞) ≤ ∞)
  have hb : Comparison.Variation.Coordinates.IsSmoothVariation (I := I) (fun t s => f s t) := by
    have hh : ContMDiff (𝓘(ℝ,ℝ).prod Iᵣ) (𝓘(ℝ,ℝ).prod Iᵣ) ∞ (fun z : ℝ × ℝ => (z.2,z.1)) :=
      contMDiff_snd.prodMk contMDiff_fst
    exact (hf.comp hh).of_le (by decide : ((8:ℕ) : WithTop ℕ∞) ≤ ∞)
  have hu : ContMDiff Iᵣ I ∞ (f 0) := hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hv : ContMDiff Iᵣ I ∞ (fun s => f s 0) := hf.comp (contMDiff_id.prodMk contMDiff_const)
  have hU := variationField_chartRep_differentiableAt (I := I) f ha 0
  have hV := variationField_chartRep_differentiableAt (I := I) _ hb 0
  have he := h.pure_derivative hv (Y := V) hV hp
  change D.reflect (f 0 0) (covDerivAlong (I := I) g (fun s => f s 0) V 0) =
      c • covDerivAlong (I := I) g (fun s => f s 0) V 0 at he
  have heq : covDerivAlong (I := I) g (fun s => f s 0) V 0 =
      covDerivAlong (I := I) g (f 0) U 0 := commute_ds_dt_intrinsic g f ha 0
  rw [heq] at he
  have hz : g.inner (f 0 0) (covDerivAlong (I := I) g (f 0) U 0) (U 0) = 0 :=
    h.orthogonal hc he hq
  have hh := inner_deriv_at (n := ∞) (by simp) g (f 0) U U 0 (hu 0) hU hU
  rw [g.symm (f 0 0) (U 0),hz,add_zero] at hh
  exact hh

end TangentReflection
end AncientKRF.TwoPlanes
end
