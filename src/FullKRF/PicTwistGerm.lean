import FullKRF.PicTwistGap
import FullKRF.PicMovingFrame

/-! # Local continuation of a compatible complex structure by adapted frames -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}


omit [SigmaCompactSpace M] [T2Space M]
variable {s : Set M}
def TwistGerm (G : SmoothRiemannianMetric Iₙ M)
    (x : M) (f : M → FEnd) : Prop :=
  ∀ᶠ y in 𝓝 x, Twist G (x := y) (f y) ∧
    ∀ U V : SmoothField Iₙ M, ContMDiffAt Iₙ Iᵣ ∞ (fun z => G.inner z (f z (U z)) (V z)) y

theorem MovingFrame.extend_twist (h : MovingFrame G s X) (ho : IsOpen s) (hx : x ∈ s)
    (hp : Twist G (x := x) P) :
    ∃ f : M → FEnd, Branch (TwistGerm G) s f ∧ f x = P := by
  let C := fun i j => G.inner x (P (X i x)) (X j x)
  have he (y : M) : ∃ L : FEnd, y ∈ s → Twist G (x := y) L ∧
      (y = x → L = P) ∧ ∀ i j, G.inner y (L (X i y)) (X j y) = C i j := by
    by_cases hy : y ∈ s
    · by_cases hxy : y = x
      · subst y
        exact ⟨P,fun _ => ⟨hp,fun _ => rfl,fun _ _ => rfl⟩⟩
      obtain ⟨A,hA,ha⟩ := h.move x hx y hy
      refine ⟨carry A P,fun _ => ⟨hp.transport hA,fun h => (hxy h).elim,fun i j => ?_⟩⟩
      rw [← ha,← ha]
      exact (congrArg (fun w => G.inner y w (A (X j x)))
        (carry_action A P (X i x))).trans (hA.metric _ _)
    exact ⟨0,fun h => (hy h).elim⟩
  choose f hf using he
  refine ⟨f,fun y hy => ?_,(hf x hx).2.1 rfl⟩
  filter_upwards [ho.mem_nhds hy] with z hz
  refine ⟨(hf z hz).1,fun U V => ?_⟩
  have hs : ContMDiff Iₙ Iᵣ ∞ (fun y => ∑ j, ∑ i, G.inner y (X j y) (V y) *
      (G.inner y (X i y) (U y) * C i j)) := by
    apply contMDiff_finsetSum
    intro j _
    apply contMDiff_finsetSum
    intro i _
    exact (Metric.contMDiff_metric_inner G (X j) V).mul
      ((Metric.contMDiff_metric_inner G (X i) U).mul contMDiff_const)
  refine (hs z).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hz] with w hw
  refine (action_components (x := w) (f w) (f := fun i => X i w) (h.orth w hw) (U w) (V w)).trans ?_
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (fun r => G.inner w (X j w) (V w) * (G.inner w (X i w) (U w) * r))
    ((hf w hw).2.2 i j)

theorem MovingFrame.agree_twist (h : MovingFrame G s X) (hc : UniqueTwist G)
    (hs : IsPreconnected s) {f k : M → FEnd} (hf : Branch (TwistGerm G) s f)
    (hk : Branch (TwistGerm G) s k) (hx : x ∈ s) (he : f x = k x) : EqOn f k s := by
  let r (y : M) := ∑ i, ∑ j, |G.inner y (f y (X i y)) (X j y) - G.inner y (k y (X i y)) (X j y)|
  have hr : ContinuousOn r s := by
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j _ z hz
    exact (((((hf z hz).self_of_nhds.2 (X i) (X j)).continuousAt).sub
      ((hk z hz).self_of_nhds.2 (X i) (X j)).continuousAt).abs).continuousWithinAt
  have hzero (y) (hyk : f y = k y) : r y = 0 := by simp [r,hyk]
  have heq (y) (hy : y ∈ s) (hy' : r y < 1) : f y = k y := by
    have hf' := (hf y hy).self_of_nhds.1
    have hk' := (hk y hy).self_of_nhds.1
    exact hf'.eq_of_close hk' (hc y _ _ hf' hk') (f := fun i => X i y) (h.orth y hy) hy'
  intro y hy
  apply heq y hy
  rw [zero_of_gap hs hr (fun z hz hl => hzero z (heq z hz hl)) hx (hzero x he) y hy]
  exact zero_lt_one

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
