import KRFRank.NestedFixed

/-! # Passing from the returning weights to inclusion of fixed components -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}

variable [CompactSpace M]

open EntropyRigidity
variable [NeZero n]

variable [ConnectedSpace M] {d z e m : ℕ}

variable {H : FastSlice h p q r} {y : M}
open Newton
variable {c d k l s : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

omit [ConnectedSpace M] [NeZero n] in
theorem StrictShrinker.return_inclusion (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0)
    (hh : ∀ w c, w ≠ 0 → Weight G x w c → Real.cos (c*θ) = 1 → Real.cos (c*t) = 1) :
    returnSpace (action h.kahler f θ) x ≤ returnSpace (action h.kahler f t) x := by
  obtain ⟨e,c,he,hc⟩ := weight_basis h.kahler h.positive x
  intro v hv
  rw [← orth_coordinates e he v]
  apply Submodule.sum_mem
  intro i _
  by_cases hi : G.inner x (e i) v = 0
  · rw [hi,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  have h₁ : G.inner x v (e i) ≠ 0 := by rw [G.symm]; exact hi
  have ht := (hc i).spin_angle (hk := h.kahler) (t := θ) (θ := 0) h.soliton hx
    (by rw [Real.cos_zero,Real.sin_zero,one_smul,zero_smul,add_zero]; exact hv) h₁
  rw [sub_zero] at ht
  have hi' := hh _ _ (e.ne_zero i) (hc i) ht
  have hs := Real.sin_sq_add_cos_sq (c i*t)
  rw [hi'] at hs
  rw [mem_returnSpace,(hc i).linearization h.kahler h.soliton hx,hi',
    show Real.sin (c i*t) = 0 by nlinarith only [hs],one_smul,zero_smul,add_zero]

theorem StrictShrinker.single_return (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (ha : a ≠ 0) (ht : 0 < t)
    (hr : Real.cos (a*(2*Real.pi/t)) = 1)
    (hh : ∀ w c, w ≠ 0 → Weight G x w c → Real.cos (c*(2*Real.pi/t)) = 1 → c = a ∨ c = 0) :
    fixedComponent (action h.kahler f (2*Real.pi/t)) x ⊆
      fixedComponent (action h.kahler f (2*Real.pi/|a|)) x := by
  refine h.nested_fixed hx (fun _ hv => h.fixed_lift hx ht ha hr hv)
    (h.return_inclusion hx ?_)
  intro w c hw hc hret
  rcases hh _ _ hw hc hret with e|e
  · rw [e]
    exact (angle_at_period (abs_pos.mpr ha) (.inr rfl)).1
  rw [e,zero_mul,Real.cos_zero]


end Soliton
end AncientKRF
end
