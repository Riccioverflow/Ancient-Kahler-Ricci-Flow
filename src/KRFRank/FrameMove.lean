import KRFRank.FrameStep

/-! # Moving a signed frame to a strict bound on the same component -/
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

variable [CompactSpace M] [NeZero n]

theorem SignedFrame.move (H : SignedFrame G f (action hk f t) p σ δ x e)
    (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hn : gradFun G f x ≠ 0) (hσ : σ ≠ 0) :
    ∃ (y : M) (d : ι → Tw y) (ε : ℝ), δ < ε ∧ -σ * f x < -σ * f y ∧
      SignedFrame G f (action hk f t) p σ ε y d := by
  let : NeZero Rk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  have hc : RiemannianMetricComplete G := by constructor; infer_instance
  have hA := fixed_apply H.mem
  have hv := (returnSpace (action hk f t) x).smul_mem (-σ) (grad_return hs hA)
  obtain ⟨γ,hγ,hg,h₀,hd,hfix⟩ := fixed_geodesic hc (action hk f t)
    (action_isometry hk hs t) hA _ (mem_returnSpace.mp hv)
  subst x
  choose L hL hL' using fun i => line_transport hk hγ (e i)
  have he : SignedFrame G f (action hk f t) p σ δ (γ 0) (fun i => L i 0) :=
    (show (fun i => L i 0) = e from funext hL).symm ▸ H
  have hh (i) := (hL' i).mono fun _ ht => And.intro ht.1 ht.2.1
  obtain ⟨s,hf,ε,hε,hS⟩ := (SignedFrame.along (L := L) hk hs hb hγ hg hfix hn hσ hd he hh).exists
  exact ⟨γ s,fun i => L i s,ε,hε,hf,hS⟩

end Soliton
end AncientKRF
end
