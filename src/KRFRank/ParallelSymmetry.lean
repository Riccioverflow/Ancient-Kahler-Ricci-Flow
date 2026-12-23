import KRFRank.CartanGlobal
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.TensorDerivativeAlong
import DifferentialGeometry.Geometry.Operator.CovariantTensor

/-! # Vanishing covariant curvature derivative implies Hermitian symmetry -/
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
variable [NeZero n] [CompactSpace M] {g : SmoothRiemannianMetric (𝓡 n) M}

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open CovariantDerivativeAlong

def ParallelCurvature (g : SmoothRiemannianMetric (𝓡 n) M) : Prop :=
  ∀ x, metricNabla0S g (metricRm04 g) x = 0

omit [NeZero n] [CompactSpace M] [ConnectedSpace M] [SigmaCompactSpace M] in
theorem ParallelCurvature.radial (h : ParallelCurvature g) : ParallelRadial g := by
  intro γ hγ A B V hA hB hV ha hb hv
  let Z : Fin 4 → ∀ t, TangentSpace I₁ (γ t) := ![B,V,V,A]
  let f := fun t => metricRm04 g (γ t) (fun i => Z i t)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 t := by
    have dZ (i) : DifferentiableAt ℝ (chartRepAt (I := I₁) γ (Z i) t) t := by
      fin_cases i
      · exact hB _ ht
      · exact hV _ ht
      · exact hV _ ht
      · exact hA _ ht
    have pZ (i) : covDerivAlong (I := I₁) g γ (Z i) t = 0 := by
      fin_cases i
      · exact hb _ ht
      · exact hv _ ht
      · exact hv _ ht
      · exact ha _ ht
    have d := tensor_eval_deriv g (metricRm04 g) γ Z t
      (hγ.contMDiffAt.mdifferentiableAt (by norm_num)) dZ
    have hu (i : Fin 4) : metricRm04 g (γ t) (Function.update (fun j => Z j t) i
        (covDerivAlong (I := I₁) g γ (Z i) t)) = 0 :=
      (metricRm04 g (γ t)).map_coord_zero i (by rw [Function.update_self,pZ])
    simp only [hu,Finset.sum_const_zero,add_zero] at d
    have hh := h (γ t)
    rw [metricNabla0S_apply] at hh
    erw [hh] at d
    exact d
  have he (s) : f s = Symmetry.radial g (γ s) (A s) (B s) (V s) := by
    unfold f Symmetry.radial
    rw [← eq_inner_riem,metricRm04StandardAt_apply]
    change metricRm04At g (γ s) _ = metricRm04At g (γ s) _
    congr 1
    funext i
    fin_cases i <;> rfl
  intro t ht
  rw [← he,← he]
  exact constant_of_has_deriv_right_zero (f := f)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s ⟨hs.1,hs.2.le⟩).hasDerivWithinAt) t ht

/-- It suffices to prove vanishing of ∇Rm on arbitrarily early time slices. -/
theorem compact_of_nabla_zero (h : F.KappaSolution J κ)
    (hp : ∀ t ≤ 0, ∃ a ≤ t, ParallelCurvature (F.S.metric a)) :
    CompactHermitianSymmetric F J := by
  apply compact_of_parallel_past h
  intro t ht
  obtain ⟨a,ha,he⟩ := hp t ht
  exact ⟨a,ha,he.radial⟩

end Symmetry
end AncientKRF
end
