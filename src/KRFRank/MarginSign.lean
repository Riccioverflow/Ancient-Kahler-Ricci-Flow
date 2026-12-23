import KRFRank.ReducedFrame

/-! # The scalar estimate for the reduced form along the signed gradient -/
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


open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates
variable {γ : ℝ → M} {U W : ∀ s, TangentSpace (𝓡 n) (γ s)}
    {L : ι → ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "Vγ" => velocity (I := I₁) γ
variable {k : ℝ}

omit [T2Space M] in
theorem metric_square_bound (G : SmoothRiemannianMetric I₁ M) (x : M) (u v : Tw x)
    (hu : u ≠ 0) :
    (G.inner x u v)^2 ≤ G.inner x u u * G.inner x v v := by
  have h := metric_inner_self_nonneg G x (G.inner x u u • v - G.inner x u v • u)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,
    G.symm x v u] at h
  apply le_of_mul_le_mul_left _ (G.pos x u hu)
  linarith only [h]

theorem margin_sign {σ D Q H P R S k δ : ℝ} (hσ : 0 < σ*D) (hδ : 0 ≤ δ)
    (hQ : 0 < Q) (hR : 0 < R) (hk : P = 2*k*D) (hp : P^2 ≤ Q*S)
    (hn : D*H + δ*S ≤ 0) :
    σ*Q*H - D*(σ*R) + δ*(2*k*(σ*P)) < 0 := by
  have hi : 0 < σ^2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hσ.ne')
  have hd : 0 < D^2 := sq_pos_of_ne_zero (right_ne_zero_of_mul hσ.ne')
  apply neg_of_mul_neg_right _ hσ.le
  calc
    _ = σ^2 * Q * (D*H + δ*S) + σ^2 * δ * (P^2-Q*S) - σ^2 * D^2 * R := by
      rw [hk]
      ring
    _ < 0 := sub_neg.mpr (lt_of_le_of_lt
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_pos hi hQ).le hn)
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hi.le hδ) (sub_nonpos.mpr hp)))
      (mul_pos (mul_pos hi hd) hR))


end Soliton
end AncientKRF
end
