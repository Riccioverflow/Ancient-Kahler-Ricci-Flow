import KRFRank.SelectCost
import KRFRank.RiseSize

/-! # Precomposition and one additional unit of gradient time -/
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
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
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

open EntropyRigidity

open Band.Window Frankel
variable {f₁ f₂ : C^∞⟮𝓘(ℝ,E),M;ℝ⟯} {c d : ℝ}

def riseMap (g : SmoothRiemannianMetric I₁ M) (f : SF) (t : ℝ) : M ≃ₘ⟮I₁,I₁⟯ M where
  toFun := rise g f t
  invFun := rise g f (-t)
  left_inv x := by
    change (rise g f (-t) ∘ rise g f t) x = _
    rw [← rise_add,add_neg_cancel,rise_zero]
    rfl
  right_inv x := by
    change (rise g f t ∘ rise g f (-t)) x = _
    rw [← rise_add,neg_add_cancel,rise_zero]
    rfl
  contMDiff_toFun := rise_smooth g f t
  contMDiff_invFun := rise_smooth g f (-t)

theorem expansion_add (g : SmoothRiemannianMetric I₁ M) (f : SF)
    (x : M) (v : V x) (a b : ℝ) :
    expansion g f x v (a+b) =
      expansion g f (rise g f a x) (mfderiv I₁ I₁ (rise g f a) x v) b := by
  unfold expansion
  rw [rise_add,mfderiv_comp_apply _ ((rise_smooth g f b).mdifferentiableAt (by decide))
    ((rise_smooth g f a).mdifferentiableAt (by decide))]
  rfl

variable {k : ℕ} {C C' : ℝ}

theorem SlowSpace.mono (h : SlowSpace g f k C t x) (hle : C ≤ C') :
    SlowSpace g f k C' t x := by
  obtain ⟨U,hU,hu⟩ := h
  refine ⟨U,hU,fun v hv => (hu v hv).trans (mul_le_mul_of_nonneg_right hle ?_)⟩
  simpa only [expansion_zero] using expansion_nonneg g f x v 0

theorem SlowSpace.before (h : SlowSpace g f k C t (rise g f s x)) (hC : 0 ≤ C)
    (hb : ∀ v : V x, expansion g f x v s ≤ C' * g.inner x v v) :
    SlowSpace g f k (C*C') (s+t) x := by
  let e := ((riseMap g f s).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv
  obtain ⟨U,hU,hu⟩ := h
  refine ⟨U.map e.symm.toLinearMap,hU.trans_eq (e.symm.submoduleMap U).finrank_eq,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  rw [expansion_add, mul_assoc]
  have he : mfderiv I₁ I₁ (rise g f s) x (e.symm.toLinearMap w) = w := e.apply_symm_apply w
  rw [he]
  refine (hu w hw).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have hh := hb (e.symm.toLinearMap w)
  unfold expansion at hh
  rwa [he] at hh

theorem SlowSpace.after (h : SlowSpace g f k C t x) (hC : 0 ≤ C')
    (hb : ∀ (y : M) (v : V y), expansion g f y v s ≤ C' * g.inner y v v) :
    SlowSpace g f k (C'*C) (t+s) x := by
  obtain ⟨U,hU,hu⟩ := h
  refine ⟨U,hU,fun v hv => ?_⟩
  rw [expansion_add, mul_assoc]
  exact (hb _ _).trans (mul_le_mul_of_nonneg_left (hu v hv) hC)


end AncientKRF.Soliton.Hamiltonian
end
