import KRFRank.SpinCompact

/-! # Selecting an eigenvector of the prescribed phase improving a strict Ricci test -/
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


theorem turns.select (hb : StrictBK G J) (hs : gradientRicciSoliton G f 1)
    (hx : gradFun G f x = 0) (hu : G.inner x u u = 1)
    (ht : turns J (action hk f t) (b*t) x u)
    (hi : σ * (1/2-b) < σ * ricciTensor G x u u) :
    ∃ (c : ℝ) (w : Tw x), G.inner x w w = 1 ∧ Weight G x w c ∧
      σ*c < σ*b ∧ Real.cos ((c-b)*t) = 1 := by
  obtain ⟨e,d,he,hd⟩ := weight_basis hk hb x
  have hsq : ∑ i, (G.inner x (e i) u)^2 = 1 := by
    have h₁ := congrArg (G.inner x u) (orth_coordinates e he u)
    rw [hu] at h₁
    simp only [map_sum,map_smul,smul_eq_mul] at h₁
    simpa only [sq,G.symm x u] using h₁
  have hl : ∃ i, G.inner x (e i) u ≠ 0 ∧ σ * d i < σ * b := by
    by_contra! hn
    have hle : σ * b ≤ σ * hessFun G f x u u := by
      rw [hess_weight_sum hs he hd,Finset.mul_sum]
      conv_lhs => rw [← mul_one (σ*b),← hsq,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← mul_assoc σ]
      by_cases hz : G.inner x (e i) u = 0
      · simp [hz]
      exact mul_le_mul_of_nonneg_right (hn i hz) (sq_nonneg _)
    have hh := hs x u u
    rw [hu] at hh
    linarith only [hi,hle,congrArg (σ * ·) hh]
  obtain ⟨i,hne,hc⟩ := hl
  refine ⟨d i,e i,(he i i).trans (ite_eq_left rfl),hd i,hc,?_⟩
  rw [sub_mul]
  exact (hd i).spin_angle (hk := hk) (t := t) (θ := b*t) hs hx ht
    ((G.symm x u (e i)).trans_ne hne)

end Soliton
end AncientKRF
end
