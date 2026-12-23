import KRFRank.SpinCompact

/-! # Signed Ricci maximum above a signed potential threshold -/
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
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply



open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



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


theorem upper_maximizer {X : Type*} [TopologicalSpace X] {S : Set X} {z : X}
    (hc : IsCompact S) (hz : z ∈ S) {P Q : X → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    (σ : ℝ) :
    ∃ y ∈ S, σ * P z ≤ σ * P y ∧ σ * Q z ≤ σ * Q y ∧
      ∀ b ∈ S, σ * P z ≤ σ * P b → σ * Q b ≤ σ * Q y := by
  let T := S ∩ {x : X | σ * P z ≤ σ * P x}
  have ht : IsCompact T := hc.inter_right
    (isClosed_le continuous_const (continuous_const.mul hP))
  have hn : z ∈ T := ⟨hz,le_refl (σ * P z)⟩
  have hr : Continuous (fun b : X => σ * Q b) := continuous_const.mul hQ
  obtain ⟨y,hy,hm⟩ := ht.exists_isMaxOn ⟨z,hn⟩ hr.continuousOn
  exact ⟨y,hy.1,hy.2,hm hn,fun b hb hl => hm (show b ∈ T from ⟨hb,hl⟩)⟩

theorem spin_max (hk : IsKahler G J) (hp : A p = p)
    (hu : (⟨x,u⟩ : TM) ∈ spinSet G J A p θ)
    (f : C^∞⟮I₁,M;ℝ⟯) (σ : ℝ) :
    ∃ (y : M) (w : Tw y), (⟨y,w⟩ : TM) ∈ spinSet G J A p θ ∧
      σ * f x ≤ σ * f y ∧ σ * ricciTensor G x u u ≤ σ * ricciTensor G y w w ∧
      ∀ (z : M) (v : Tw z), (⟨z,v⟩ : TM) ∈ spinSet G J A p θ →
        σ * f x ≤ σ * f z → σ * ricciTensor G z v v ≤ σ * ricciTensor G y w w := by
  let P := fun z : TM => f z.proj
  let Q := fun z : TM => ricciTensor G z.proj z.2 z.2
  have hP : Continuous P := f.contMDiff.continuous.comp
    (FiberBundle.continuous_proj Eu (TangentSpace I₁))
  obtain ⟨b,hb,h₁,h₂,hm⟩ := upper_maximizer (P := P) (Q := Q)
    (compact_spinSet hk hp θ) hu hP (readRic_cont G) σ
  exact ⟨b.proj,b.2,hb,h₁,h₂,fun z v => hm ⟨z,v⟩⟩

end Soliton
end AncientKRF
end
