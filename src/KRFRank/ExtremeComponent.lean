import KRFRank.ConnectedSublevel
import KRFRank.InteriorCritical

/-! # Each global extreme level belongs to a single fixed component at every time -/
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


variable [ConnectedSpace M]

theorem StrictShrinker.extreme_connected (h : StrictShrinker G J f)
    (hp : (∀ z, f p ≤ f z) ∨ (∀ z, f z ≤ f p)) :
    IsPreconnected {z | f z = f p} := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Eu M
  obtain ⟨σ,hσ,hs⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ ∀ z, σ * f p ≤ σ * f z := by
    rcases hp with hl|hl
    · exact ⟨1,one_ne_zero,fun z => by simpa using hl z⟩
    exact ⟨-1,by norm_num,fun z => by simpa using hl z⟩
  have he : {z | f z = f p} = {z | signed σ f z ≤ σ * f p} := by
    ext z
    change f z = f p ↔ σ * f z ≤ σ * f p
    exact ⟨fun e => (congrArg (σ * ·) e).le,fun e =>
      mul_left_cancel₀ hσ (le_antisymm e (hs z))⟩
  rw [he]
  exact (no_pass_strict h.kahler h.positive h.soliton hσ).sublevel
    (signed σ f).contMDiff.continuous _

omit [CompactSpace M] [NeZero n] [ConnectedSpace M] [T2Space M] in
theorem extreme_critical (G : SmoothRiemannianMetric I₁ M)
    (hp : (∀ z, f p ≤ f z) ∨ (∀ z, f z ≤ f p)) (hx : f x = f p) :
    gradFun G f x = 0 := by
  rcases hp with hl|hl
  · have hm : IsLocalMin (f : M → ℝ) x := Eventually.of_forall fun z => hx.trans_le (hl z)
    exact gradientFun_eq_zero_of_isLocalMin G hm (f.contMDiff.mdifferentiable (by simp) x)
  have hm : IsLocalMax (f : M → ℝ) x := Eventually.of_forall fun z => (hl z).trans_eq hx.symm
  exact gradientFun_eq_zero_of_isLocalMax G hm (f.contMDiff.mdifferentiable (by simp) x)

theorem StrictShrinker.extreme_component (h : StrictShrinker G J f)
    (hp : (∀ z, f p ≤ f z) ∨ (∀ z, f z ≤ f p)) (hx : f x = f p) (t : ℝ) :
    x ∈ fixedComponent (action h.kahler f t) p :=
  (h.extreme_connected hp).subset_connectedComponentIn (show f p = f p from rfl)
    (fun _ hz => action_fixed h.kahler (extreme_critical G hp hz) t) hx

end Soliton
end AncientKRF
end
