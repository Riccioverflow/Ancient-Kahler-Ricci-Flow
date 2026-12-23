import KRFRank.LocalizedMoment
import KRFRank.ExceptionalCoefficient

/-! # Signed product at a point with a weight of complex multiplicity m − 1 -/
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


open Newton
omit [CompactSpace M] [ConnectedSpace M] [NeZero n] in
theorem StrictShrinker.weight_product (h : StrictShrinker G J f)
    (hm : n = 2*(m+1)) (ha : Module.finrank ℝ (weightSpace G x a) = 2*m)
    (hv : v ≠ 0) (hw : Weight G x v b) (hne : b ≠ a) :
    coeff G x (m+1) = b * a^m := by
  obtain ⟨e,c,he,hc⟩ := weight_basis h.kahler h.positive x
  obtain ⟨i,hi⟩ := hw.in_basis hv he hc
  have ht := trace_law hc
  have hl : TraceOn c (coeff G x) Finset.univ := ⟨ht.first,ht.step⟩
  rw [← hi]
  exact hl.exceptional (paired_spectrum h.kahler he hc)
    (by rw [Finset.card_univ,Fintype.card_fin,finrank_euclideanSpace_fin,hm])
    ((weight_count he hc a).trans ha) (Finset.mem_univ _) (hi ▸ hne)

omit [CompactSpace M] [ConnectedSpace M] [NeZero n] in
theorem weight_zero_of_rank (hz : Module.finrank ℝ (weightSpace G x a) = 0)
    (v) (hw : Weight G x v a) : v = 0 := by
  have he := weight_mem.mpr hw
  rw [Submodule.finrank_eq_zero.mp hz] at he
  exact he


end Soliton
end AncientKRF
end
