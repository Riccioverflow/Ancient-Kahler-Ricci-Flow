import KRFRank.SpinSet

/-! # Compactness for unit vectors of given return angle on a fixed component -/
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


def spinSet (G : SmoothRiemannianMetric I₁ M) (J : TangentJ I₁ M)
    (A : M ≃ₘ⟮I₁,I₁⟯ M) (p : M) (θ : ℝ) : Set TM :=
  {z | G.inner z.proj z.2 z.2 = 1 ∧ z.proj ∈ fixedComponent A p ∧ turns J A θ z.proj z.2}

theorem compact_spinSet (hk : IsKahler G J) (hp : A p = p) (θ : ℝ) :
    IsCompact (spinSet G J A p θ) := by
  let B (X : VF) := {z : TM | readField G X (tangentMap I₁ I₁ A z) =
    Real.cos θ * readField G X z - Real.sin θ * readField G (hk.rotate X) z}
  have hb (X) : IsClosed (B X) :=
    isClosed_eq ((readField_continuous G X).comp
      (A.contMDiff.continuous_tangentMap (by simp)))
      ((continuous_const.mul (readField_continuous G X)).sub
        (continuous_const.mul (readField_continuous G (hk.rotate X))))
  have he : spinSet G J A p θ = unitVectors G ∩
      ((fun z : TM => z.proj) ⁻¹' fixedComponent A p ∩ ⋂ X, B X) := by
    ext z
    rcases z with ⟨x,v⟩
    simp only [spinSet,mem_ofPred_eq,mem_inter_iff,unitVectors,mem_preimage,mem_iInter]
    by_cases hx : x ∈ fixedComponent A p
    · rw [turns_iff G hk (fixed_apply hx)]
      exact Iff.rfl
    simp [hx]
  rw [he]
  exact (compact_unitVectors G).inter_right (IsClosed.inter
    ((fixed_compact A.continuous hp).isClosed.preimage
      (FiberBundle.continuous_proj Eu (TangentSpace I₁))) (isClosed_iInter hb))

omit [CompactSpace M] in
theorem readRic_cont (G : SmoothRiemannianMetric I₁ M) :
    Continuous (fun z : TM => ricciTensor G z.proj z.2 z.2) := by
  have hh := continuous_test_form (metricRicci G)
  simp only [formAt,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor] at hh
  exact hh

end Soliton
end AncientKRF
end
