import KRFRank.FrameMove
import KRFRank.FrameCompact

/-! # Finding a strict signed subspace at a critical point on the same component -/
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

theorem SignedFrame.endpoint (H : SignedFrame G f (action hk f t) p σ 0 x e)
    (hs : gradientRicciSoliton G f 1) (hb : StrictBK G J)
    (hn : gradFun G f x ≠ 0) (hσ : σ ≠ 0) (hp : action hk f t p = p) :
    ∃ (y : M) (d : ι → Tw y) (ε : ℝ), 0 < ε ∧ -σ * f x < -σ * f y ∧
      SignedFrame G f (action hk f t) p σ ε y d ∧ gradFun G f y = 0 := by
  obtain ⟨z,u,ε,hε,hz,hu⟩ := H.move hs hb hn hσ
  let S := {w : FramePoint n M ι | SignedFrame G f (action hk f t) p σ ε w.base w.vec}
  have hc : IsCompact S := compact_signed hk hp f σ ε
  have hw : (⟨z,u⟩ : FramePoint n M ι) ∈ S := hu
  have hf : Continuous (fun w : FramePoint n M ι => -σ * f w.base) :=
    continuous_const.mul (f.contMDiff.continuous.comp FramePoint.base_cont)
  obtain ⟨w,hw',hm⟩ := hc.exists_isMaxOn ⟨_,hw⟩ hf.continuousOn
  have hd : SignedFrame G f (action hk f t) p σ ε w.base w.vec := hw'
  refine ⟨w.base,w.vec,ε,hε,hz.trans_le (hm hw),hd,?_⟩
  by_contra h
  obtain ⟨y,d,a,ha,hy,hD⟩ := hd.move hs hb h hσ
  have hd' : (⟨y,d⟩ : FramePoint n M ι) ∈ S :=
    ⟨hD.mem,hD.fixed,hD.orth,fun c hc => ha.le.trans (hD.sign c hc)⟩
  exact hy.not_ge (hm hd')

end Soliton
end AncientKRF
end
