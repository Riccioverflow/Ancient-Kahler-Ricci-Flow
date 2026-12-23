import KRFRank.ShiftFrameRank
import KRFRank.ReturnPair

/-! # A strict rank surplus on the fastest fixed component -/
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

theorem FastSlice.rank_gap (H : FastSlice h p q r) :
    ∃ y z : M, f y = f p ∧ f z = f q ∧ FastSlice h y z r ∧
      Module.finrank ℝ (weightSpace G z 0) < Module.finrank ℝ (weightSpace G y r) := by
  let A := action h.kahler f (2*Real.pi/r)
  have hp : A p = p := action_fixed h.kahler H.lower _
  obtain ⟨x,hx,h₀,h₁,hn,hv,hk⟩ := H.kernel_point
  obtain ⟨k,l,d,u,hk',hl,hd,hD,hU⟩ := opposite_frames hx hn hv hk
  obtain ⟨y,e,ε,hε,hy,hE,hy'⟩ := hD.endpoint h.soliton h.positive hn one_ne_zero hp
  obtain ⟨z,w,δ,hδ,hz,hW,hz'⟩ := hU.endpoint h.soliton h.positive hn (by norm_num) hp
  have hy₁ : f y = f p := (H.levels y hE.mem hy').resolve_right (by
    intro he
    linarith only [hy,h₁,he])
  have hz₁ : f z = f q := (H.levels z hW.mem hz').resolve_left (by
    intro he
    linarith only [hz,h₀,he])
  have he := H.frame_rank hy' (.inl ⟨rfl,hy₁⟩) hE hε
  have hw := H.frame_rank hz' (.inr ⟨rfl,hz₁⟩) hW hδ
  rw [Fintype.card_fin,one_mul] at he
  rw [Fintype.card_fin,neg_one_mul] at hw
  have hcy : fixedComponent A p = fixedComponent A y := connectedComponentIn_eq hE.mem
  have hcz : fixedComponent A p = fixedComponent A z := connectedComponentIn_eq hW.mem
  have hzx : x ∈ fixedComponent A z := by rw [← hcz]; exact hx
  have hr := return_rank h.kahler h.soliton (fixed_apply hW.mem) hzx
  have ha := (H.pair_rank hz').trans hr
  refine ⟨y,z,hy₁,hz₁,?_,by omega⟩
  refine ⟨H.pos,H.small,H.bound,H.estimate,hy',hz',?_,?_,unit_of_weight_rank (hk'.trans_le he),
    unit_of_weight_rank (hl.trans_le hw),?_,?_⟩
  · rw [hy₁,hz₁]
    exact H.gap
  · rw [hy₁,hz₁]
    exact H.range
  · rw [← hcy]
    exact hW.mem
  rw [← hcy,hy₁,hz₁]
  exact H.levels

end Soliton
end AncientKRF
end
