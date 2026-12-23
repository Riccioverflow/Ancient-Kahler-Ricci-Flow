import KRFRank.FixedStep

/-! # Frankel comparison at two different return times ordered by potential -/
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



variable [ConnectedSpace M] {y : M} {s : ℝ}

theorem StrictShrinker.ordered_fixed (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hy : gradFun G f y = 0) (hl : f x < f y)
    (hs : ReturnSign G x s (-1)) (ht : ReturnSign G y t 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : Real.cos (a*s) = 1) (hb' : Real.cos (b*t) = 1) :
    Module.finrank ℝ (weightSpace G x a) + Module.finrank ℝ (weightSpace G x 0) +
    (Module.finrank ℝ (weightSpace G y b) + Module.finrank ℝ (weightSpace G y 0)) < n := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hd : Disjoint (fixedComponent (action h.kahler f s) x)
      (fixedComponent (action h.kahler f t) y) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h₁ := hs.bound h (by norm_num) hx hz
    have h₂ := ht.bound h one_ne_zero hy hz'
    linarith only [hl,h₁,h₂]
  have hi := fixed_dimension h.kahler h.positive (action_isometry h.kahler h.soliton s)
    (action_isometry h.kahler h.soliton t) (action_fixed h.kahler hx _)
    (action_fixed h.kahler hy _) (h.pair_frame hx ha ha') (h.pair_frame hy hb hb') hd
  exact hi.trans_eq finrank_euclideanSpace_fin

theorem StrictShrinker.ordered_bounds (h : StrictShrinker G J f)
    (hx : gradFun G f x = 0) (hy : gradFun G f y = 0)
    (hl : f x < f y)
    (hs : ReturnSign G x s (-1)) (ht : ReturnSign G y t 1)
    (ha : a ≠ 0) (hb : b ≠ 0) (ha' : Real.cos (a*s) = 1) (hb' : Real.cos (b*t) = 1)
    (hd : Module.finrank ℝ (weightSpace G p 0) + 2 ≤ Module.finrank ℝ (weightSpace G x a))
    (he : Module.finrank ℝ (weightSpace G q 0) + 2 ≤ Module.finrank ℝ (weightSpace G y b)) :
    Module.finrank ℝ (weightSpace G p 0) + Module.finrank ℝ (weightSpace G x 0) +
    Module.finrank ℝ (weightSpace G y 0) + Module.finrank ℝ (weightSpace G q 0) + 6 ≤ n := by
  have hi := h.ordered_fixed hx hy hl hs ht ha hb ha' hb'
  obtain ⟨i,hi'⟩ := even_weightSpace h.kahler x a
  obtain ⟨j,hj⟩ := even_weightSpace h.kahler y b
  obtain ⟨k,hk⟩ := even_weightSpace h.kahler x 0
  obtain ⟨l,hl'⟩ := even_weightSpace h.kahler y 0
  have hn : Even Rk := Sphere.even_of_complex (show Eu →ₗ[ℝ] Eu from J x) (h.kahler.square x)
  rw [finrank_euclideanSpace_fin] at hn
  obtain ⟨m,hm''⟩ := hn
  omega



end Soliton
end AncientKRF
end
