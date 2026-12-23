import KRFRank.SharpBounds

/-! # Choosing a fastest weight in one specified direction at any critical point -/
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


omit [CompactSpace M] [NeZero n] in
theorem Weight.in_basis (hw : Weight G x v a) (hv : v ≠ 0)
    {e : Module.Basis (Fin Rk) ℝ (Tw x)} {c : Fin Rk → ℝ}
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hc : ∀ i, Weight G x (e i) (c i)) : ∃ i, c i = a := by
  by_contra! hn
  apply hv
  calc
    v = _ := (orth_coordinates e he v).symm
    _ = 0 := Finset.sum_eq_zero fun i _ => by rw [(hc i).orthogonal hw (hn i),zero_smul]

variable [ConnectedSpace M]

theorem signed_extreme (h : StrictShrinker G J f) (hx : gradFun G f x = 0)
    (hs : σ ≠ 0) (hl : σ*f x < σ*f q)
    {e : Module.Basis (Fin Rk) ℝ (Tw x)} {c : Fin Rk → ℝ}
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hc : ∀ i, Weight G x (e i) (c i)) :
    ∃ i, 0 < σ*c i ∧ (∀ j, σ*c j ≤ σ*c i) ∧ (∀ j, c i*c j ≤ (c i)^2) := by
  obtain ⟨a,v,hv,hw,ha⟩ := weight_toward (σ := -σ) (p := q) h hx (neg_ne_zero.mpr hs)
    (by rw [neg_mul,neg_mul]; exact neg_lt_neg hl)
  obtain ⟨k,hk⟩ := hw.in_basis (unit_nonzero hv) he hc
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun j => σ*c j) ⟨k,Finset.mem_univ k⟩
  have hi' (j) : σ*c j ≤ σ*c i := hi j (Finset.mem_univ _)
  have hp : 0 < σ*c i := lt_of_lt_of_le (by rw [hk]; simpa only [neg_mul,neg_lt_zero] using ha) (hi' k)
  refine ⟨i,hp,hi',fun j => ?_⟩
  apply le_of_mul_le_mul_left _ hp
  have h₁ := mul_le_mul_of_nonneg_right (hi' j) (sq_nonneg (c i))
  linarith only [h₁]


end Soliton
end AncientKRF
end
