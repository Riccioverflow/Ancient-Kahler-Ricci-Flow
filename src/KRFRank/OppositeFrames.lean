import KRFRank.InertiaOverlap
import KRFRank.MetricFamily

/-! # Two semidefinite frames from a nonzero vector in the radical -/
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


variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
  {e : ι → TangentSpace (𝓡 n) x}


omit [T2Space M] in
theorem opposite_frames (hx : x ∈ fixedComponent A p) (hz : v ≠ 0)
    (hv : v ∈ returnSpace A x) (hk : ∀ w ∈ returnSpace A x, hessFun G f x w v = 0) :
    ∃ (k l : ℕ) (d : Fin k → Tw x) (u : Fin l → Tw x),
      0 < k ∧ 0 < l ∧ Module.finrank ℝ (returnSpace A x) < k + l ∧
      SignedFrame G f A p 1 0 x d ∧ SignedFrame G f A p (-1) 0 x u := by
  let W := returnSpace A x
  let B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := (hessFun G f x).domRestrict₁₂ W W
  have hs (a b : W) : B a b = B b a :=
    hessFun_symm_of_boundaryless G f.contMDiff x a b
  have hn : (⟨v,hv⟩ : W) ≠ 0 := fun h => hz (congrArg Subtype.val h)
  obtain ⟨P,Q,hP,hQ,hd,h₁,h₂⟩ := inertia_overlap hs hn (fun w => hk w w.property)
  obtain ⟨d,he⟩ := signed_subspace (G := G) (f := f) hx P h₁
  obtain ⟨u,hu⟩ := signed_subspace (G := G) (f := f) hx Q h₂
  exact ⟨_,_,d,u,hP,hQ,hd,he,hu⟩

end Soliton
end AncientKRF
end
