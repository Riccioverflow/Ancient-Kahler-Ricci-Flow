import KRFRank.EntropyTest
import KRFRank.HamHessian
import KRFRank.FieldFlow
import KRFRank.RadialEquation

/-! # The positive gradient flow and its tangent energy -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula

namespace AncientKRF.Soliton.Hamiltonian
open TwoPlanes Newton Sphere.Dolbeault
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {g : SmoothRiemannianMetric 𝓘(ℝ,E) M} {J : TangentJ 𝓘(ℝ,E) M} {f : C^∞⟮𝓘(ℝ,E),M;ℝ⟯}
  {x : M}

local notation "I₁" => 𝓘(ℝ,E)
local notation "Rk" => Module.finrank ℝ E
local notation "V" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; E, V⟯
local notation "SF" => C^∞⟮I₁,M;ℝ⟯
local notation "EndF" => Cₛ^∞⟮I₁; E →L[ℝ] E, (fun y : M => V y →L[ℝ] V y)⟯


open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable [CompleteSpace E] [CompactSpace M]
variable {s t a b : ℝ} {v : TangentSpace 𝓘(ℝ,E) x}

def rise (g : SmoothRiemannianMetric I₁ M) (f : SF) := fieldFlow (gradG g f)

theorem rise_regular (g : SmoothRiemannianMetric I₁ M) (f : SF) :
    ContMDiff (ModelWithCorners.prod Iᵣ I₁) I₁ ∞ (fun z : ℝ × M => rise g f z.1 z.2) :=
  fieldFlow_regular _

theorem rise_smooth (g : SmoothRiemannianMetric I₁ M) (f : SF) (t : ℝ) :
    ContMDiff I₁ I₁ ∞ (rise g f t) :=
  (rise_regular g f).comp (contMDiff_const.prodMk contMDiff_id)

theorem orbit_smooth (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) :
    ContMDiff Iᵣ I₁ ∞ (fun t => rise g f t x) :=
  (rise_regular g f).comp (contMDiff_id.prodMk contMDiff_const)

@[simp] theorem rise_zero (g : SmoothRiemannianMetric I₁ M) (f : SF) : rise g f 0 = id :=
  fieldFlow_zero _

theorem rise_add (g : SmoothRiemannianMetric I₁ M) (f : SF) (s t : ℝ) :
    rise g f (s+t) = rise g f t ∘ rise g f s :=
  funext fun x => curveAt_add (gradG g f) ((gradG g f).contMDiff.of_le (by decide))
    (complete_field (gradG g f)) x s t

theorem rise_velocity (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (s : ℝ) :
    mfderiv Iᵣ I₁ (fun t => rise g f t x) s (1:ℝ) = gradFun g f (rise g f s x) :=
  fieldFlow_velocity (gradG g f) s x

open EntropyRigidity

theorem rise_deriv (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (s : ℝ) :
    HasDerivAt (fun t => f (rise g f t x)) (gradSq g f (rise g f s x)) s := by
  have h := potential_deriv g f (orbit_smooth g f x) s
  unfold slopeOn at h
  change HasDerivAt _ (g.inner _ (gradFun g f (rise g f s x))
    (mfderiv Iᵣ I₁ (fun t => rise g f t x) s (1:ℝ))) s at h
  rw [rise_velocity] at h
  exact h

def expansion (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (v : V x) (t : ℝ) :=
  g.inner (rise g f t x) (mfderiv I₁ I₁ (rise g f t) x v) (mfderiv I₁ I₁ (rise g f t) x v)

@[simp] theorem expansion_zero (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (v : V x) :
    expansion g f x v 0 = g.inner x v v := by
  rw [expansion,rise_zero,mfderiv_id]
  rfl

theorem expansion_deriv (g : SmoothRiemannianMetric I₁ M) (f : SF) (x : M) (v : V x) (s : ℝ) :
    HasDerivAt (expansion g f x v)
      (2 * hessFun g f (rise g f s x) (mfderiv I₁ I₁ (rise g f s) x v)
        (mfderiv I₁ I₁ (rise g f s) x v)) s := by
  let U := fun t => mfderiv I₁ I₁ (rise g f t) x v
  let c := fun t => rise g f t x
  have h : LinearVariation g (gradG g f) c U := fieldFlow_variation _ _ _ _
  have he := inner_self_hasDerivAt_along (by decide) g c U s (orbit_smooth g f x s) (h.diff s)
  rw [h.ode] at he
  rw [← inner_hess]
  exact he


end AncientKRF.Soliton.Hamiltonian
end
