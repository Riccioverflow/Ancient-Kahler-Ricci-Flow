import KRFRank.PairTest
import KRFCover.Rotate
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.Smoothness
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.TensorDerivativeAlong

/-! # Transport of a pair of complex lines through a base point -/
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


def Stationary (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (U : ∀ s, TangentSpace I (γ s)) (t : ℝ) : Prop :=
  DifferentiableAt ℝ (chartRepAt (I := I) γ U t) t ∧ covDerivAlong (I := I) g γ U t = 0

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem line_transport (hk : IsKahler g J) (hγ : ContMDiff Iᵣ I ∞ γ)
    (u : TangentSpace I (γ 0)) :
    ∃ U : ∀ s, TangentSpace I (γ s), U 0 = u ∧
      ∀ᶠ t in 𝓝 (0:ℝ), Stationary g γ U t ∧
        Stationary g γ (fun s => J (γ s) (U s)) t ∧
        g.inner (γ t) (U t) (U t) = g.inner (γ 0) u u := by
  obtain ⟨δ,hδ,U,hu,hd,hp,hs⟩ :=
    Construction.parallelTransport_section_contMDiffOn_Ioo g γ hγ zero_lt_one u
  let l := -(δ/2)
  let r := δ/2
  have h₀ : (0:ℝ) ∈ Ioo l r := ⟨neg_neg_of_pos (half_pos hδ),half_pos hδ⟩
  have hsub : Icc l r ⊆ Ioo (-δ) (1+δ) := by
    intro s hv
    dsimp [l,r] at hv
    exact ⟨by linarith only [hv.1,hδ],by linarith only [hv.2,hδ]⟩
  have hi := Construction.parallel_transport_preserves_inner_product g γ (N := 2) le_rfl
    (hγ.of_le (by decide)) (lo := l) (hi := r) U U (fun _ h => hd _ (hsub h))
    (fun _ h => hd _ (hsub h)) (fun _ h => hp _ (hsub h)) (fun _ h => hp _ (hsub h))
  refine ⟨U,hu,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds h₀] with t ht
  have ht' := hsub (Ioo_subset_Icc_self ht)
  obtain ⟨hJ,hJ'⟩ := Cover.rotate_along hk U t (hs.contMDiffAt (isOpen_Ioo.mem_nhds ht'))
  refine ⟨⟨hd t ht',hp t ht'⟩,⟨?_,?_⟩,?_⟩
  · exact ((contMDiffAt_tangentField_iff (V := fun s => J (γ s) (U s))).mp hJ).2.differentiableAt
      (by simp)
  · rw [hJ',hp t ht',map_zero]
  rw [← hu,hi t (Ioo_subset_Icc_self ht),hi 0 (Ioo_subset_Icc_self h₀)]

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem stationary_derivative {s : ℕ} (A : Tensor0SField (I := I) (M := M) (n := ∞) s)
    (hγ : ContMDiff Iᵣ I ∞ γ) (V : Fin s → ∀ t, TangentSpace I (γ t)) {t : ℝ}
    (hV : ∀ i, Stationary g γ (V i) t) :
    HasDerivAt (fun r => A (γ r) (fun i => V i r))
      (metricNabla0S g A (γ t) (Fin.cons (mfderiv Iᵣ I γ t (1:ℝ)) (fun i => V i t))) t := by
  have hd := tensor_eval_deriv g A γ V t
    (hγ.contMDiffAt.mdifferentiableAt (by simp)) (fun i => (hV i).1)
  have hz (i) : A (γ t) (Function.update (fun j => V j t) i
      (covDerivAlong (I := I) g γ (V i) t)) = 0 :=
    (A (γ t)).map_coord_zero i (by rw [Function.update_self,(hV i).2])
  simp only [hz,Finset.sum_const_zero,add_zero] at hd
  rw [metricNabla0S_apply]
  exact hd

end AncientKRF.TwoPlanes
end
