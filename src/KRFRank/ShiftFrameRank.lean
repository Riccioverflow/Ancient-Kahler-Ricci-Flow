import KRFRank.EndpointShift

/-! # Strict definiteness preserves the frame rank under the Hessian -/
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


theorem SignedFrame.shift_independent (H : SignedFrame G f A p σ δ x e)
    (hs : gradientRicciSoliton G f 1) (hd : 0 < δ) :
    LinearIndependent ℝ (fun i => Newton.shift G x (e i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hn
  have hne : c ≠ 0 := fun he => hn (congrFun he i)
  let d := ‖c‖⁻¹ • c
  have hh := H.sign d (norm_smul_inv_norm hne)
  have hz : Newton.shift G x (combination e c) = 0 := by
    simpa only [combination,map_sum,map_smul] using hc
  have he : combination e d = ‖c‖⁻¹ • combination e c := by
    simp only [combination,d,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]
  have h₀ : leviCivitaConnection G (gradG G f) x (combination e d) = 0 := by
    rw [shift_gradient hs]
    change Newton.shift G x (combination e d) = 0
    rw [he,map_smul,hz,smul_zero]
  rw [hessFun_eq_cov_grad G f.contMDiff] at hh
  change δ ≤ σ * G.inner x (leviCivitaConnection G (gradG G f) x (combination e d))
    (combination e d) at hh
  rw [h₀,map_zero] at hh
  change δ ≤ σ * 0 at hh
  rw [mul_zero] at hh
  exact hd.not_ge hh

variable [CompactSpace M] [NeZero n]

theorem FastSlice.frame_rank (H : FastSlice h p q r)
    (hx : gradFun G f x = 0) (hσ : (σ = 1 ∧ f x = f p) ∨ (σ = -1 ∧ f x = f q))
    (he : SignedFrame G f (action h.kahler f (2*Real.pi/r)) p σ δ x e)
    (hd : 0 < δ) :
    Fintype.card ι ≤ Module.finrank ℝ (weightSpace G x (σ*r)) := by
  rw [← finrank_span_eq_card (he.shift_independent h.soliton hd)]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact H.endpoint_shift hx hσ (he.fixed i)

end Soliton
end AncientKRF
end
