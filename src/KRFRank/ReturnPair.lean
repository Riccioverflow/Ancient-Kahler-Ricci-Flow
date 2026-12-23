import KRFRank.ReturnRank

/-! # The fastest negative weight and the zero weight both return -/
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


omit [NeZero n] in
theorem FastSlice.pair_rank (H : FastSlice h p q r) (hx : gradFun G f x = 0) :
    Module.finrank ℝ (weightSpace G x (-r)) + Module.finrank ℝ (weightSpace G x 0) ≤
      Module.finrank ℝ (returnSpace (action h.kahler f (2*Real.pi/r)) x) := by
  have hs (a : ℝ) (ha : a = 0 ∨ |a| = r) :
      weightSpace G x a ≤ returnSpace (action h.kahler f (2*Real.pi/r)) x := by
    intro v hv
    obtain ⟨hc,hs⟩ := angle_at_period H.pos ha
    rw [mem_returnSpace,(weight_mem.mp hv).linearization h.kahler h.soliton hx,hc,hs,
      one_smul,zero_smul,add_zero]
  have hi : weightSpace G x (-r) ⊓ weightSpace G x 0 = ⊥ := by
    apply eq_bot_iff.mpr
    rintro w ⟨hw,hw'⟩
    have he := Newton.shift_weight (weight_mem.mp hw)
    rw [Newton.shift_weight (weight_mem.mp hw'),zero_smul] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr H.pos.ne')
  rw [← Submodule.finrank_sup_add_finrank_inf_eq,hi,finrank_bot,add_zero]
  exact Submodule.finrank_mono (sup_le (hs _ (.inr (by rw [abs_neg,abs_of_pos H.pos])))
    (hs _ (.inl rfl)))

omit [CompactSpace M] [NeZero n] in
theorem unit_of_weight_rank (hr : 0 < Module.finrank ℝ (weightSpace G x a)) :
    ∃ u, G.inner x u u = 1 ∧ Weight G x u a := by
  let W := weightSpace G x a
  obtain ⟨d,hd⟩ := orthogonal_family G W.subtype Subtype.val_injective
  let i : Fin (Module.finrank ℝ W) := ⟨0,hr⟩
  exact ⟨(d i).val,by simpa using hd i i,weight_mem.mp (d i).property⟩

end Soliton
end AncientKRF
end
