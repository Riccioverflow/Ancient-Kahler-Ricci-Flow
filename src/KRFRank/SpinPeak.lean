import KRFRank.SpinStep
import KRFRank.SpinMaximum

/-! # Maximizing a signed Ricci value while keeping a signed potential threshold -/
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

variable [NeZero n]

theorem spin_peak (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hb : StrictBK G J) (hσ : σ ≠ 0)
    (hp : action hk f t p = p)
    (hu : (⟨x,u⟩ : TM) ∈ spinSet G J (action hk f t) p θ) :
    ∃ (y : M) (w : Tw y), (⟨y,w⟩ : TM) ∈ spinSet G J (action hk f t) p θ ∧
      σ * f x ≤ σ * f y ∧ σ * ricciTensor G x u u ≤ σ * ricciTensor G y w w ∧
      gradFun G f y = 0 ∧
      ∀ (z : M) (v : Tw z), (⟨z,v⟩ : TM) ∈ spinSet G J (action hk f t) p θ →
        σ * f x ≤ σ * f z → σ * ricciTensor G z v v ≤ σ * ricciTensor G y w w := by
  obtain ⟨y,w,hy,hf,hr,hm⟩ := spin_max hk hp hu f σ
  refine ⟨y,w,hy,hf,hr,?_,hm⟩
  by_contra he
  have hi : improving G f σ y (σ • gradFun G f y) := .inl ⟨he,hσ,rfl⟩
  have ha : (mfderiv I₁ I₁ (action hk f t) y (σ • gradFun G f y) : Eu) =
      (σ • gradFun G f y : Tw y) := by
    have hA : action hk f t y = y := fixed_apply hy.2.1
    rw [map_smul,action_grad hk hs]
    exact congrArg (fun z : M => σ • (gradFun G f z : Eu)) hA
  obtain ⟨z,v,hz,hl,hr⟩ := improving.step (u := w) (p := p) (θ := θ) (A := action hk f t) hk hs hb hi (action_isometry hk hs t) ha hy
  exact hr.not_ge (hm z v hz (hf.trans hl.le))

end Soliton
end AncientKRF
end
