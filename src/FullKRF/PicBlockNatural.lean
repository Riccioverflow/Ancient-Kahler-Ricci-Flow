import FullKRF.PicBlockMirror
import FullKRF.PicBlockTransport
import KRFRank.SpectralJacobi

/-! # Reflections commuting with parallel transport and radial curvature -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
variable {γ : ℝ → M} {U V : ∀ t, TangentSpace (𝓡 n) (γ t)}
    {D : TangentReflection G}

structure Reflects (G : SmoothRiemannianMetric Iₙ M) (D : TangentReflection G) : Prop where
  orth : D.Orthogonal
  symm : ∀ (x : M) (u v : TangentSpace Iₙ x), G.inner x (D.reflect x u) v =
    G.inner x u (D.reflect x v)
  radial : ∀ (x : M) (u v w : TangentSpace Iₙ x),
    G.inner x u (riemannOp (leviCivitaConnection G) x w v v) =
    G.inner x (D.reflect x u) (riemannOp (leviCivitaConnection G) x (D.reflect x w) v v)
  move : ∀ {γ : ℝ → M} (hγ : ContMDiff Iᵣ Iₙ ∞ γ) {b : ℝ} (hb : 0 < b),
    let A := parallelTransportLinearEquivOnIcc G γ (hγ.of_le (by decide)) hb
    ∀ u, D.reflect (γ b) (A u) = A (D.reflect (γ 0) u)

omit [SigmaCompactSpace M]
theorem ProjectionField.reflects (hl : ProjectionField G L) (hp : ParallelNull G)
    (hc : Commuting G) (ha : ∀ y, NullAlgebra G y) : Reflects G (mirror G L) := by
  refine ⟨mirror_orthogonal hl.block, fun y => Block.mirror_symm (hl.block y),
    fun y => Block.mirror_radial (hl.block y) (ha y),?_⟩
  intro γ hγ b hb A u
  let h₂ : ContMDiff Iᵣ Iₙ (2 : ℕ∞) γ := hγ.of_le (by decide)
  let W := parallelTransportSectionOnIcc G γ h₂ hb
  have hw (v) (t) (ht : t ∈ Icc 0 b) : Stationary G γ (W v) t :=
    ⟨parallelTransportSectionOnIcc_differentiableAt _ _ _ _ _ ht,
     parallelTransportSectionOnIcc_covDerivAlong _ _ _ _ _ ht⟩
  have he : L (γ b) (A u) = A (L (γ 0) u) := by
    apply inner_ext_at G
    intro w
    obtain ⟨v,rfl⟩ := A.surjective w
    rw [(hp hγ hb).metric]
    have h₀ (q) : W q 0 = q := parallelTransportSectionOnIcc_initial G γ h₂ hb q
    have hh := hl.local_along hp hc hγ hb (hw u) (hw v)
    rw [h₀,h₀] at hh
    exact hh
  rw [mirror_apply,mirror_apply,he,map_sub,map_smul]

theorem Reflects.along (h : Reflects G D)
    (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hU : ∀ r ∈ Icc (0:ℝ) 1, Stationary G γ U r)
    (hV : ∀ r ∈ Icc (0:ℝ) 1, Stationary G γ V r)
    (h₀ : V 0 = D.reflect (γ 0) (U 0)) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    V r = D.reflect (γ r) (U r) := by
  rcases hr.1.eq_or_lt with rfl | hpos
  · exact h₀
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) hr.2
  rw [stationary_endpoint hγ hpos V (fun _ ht => hV _ (hsub ht)),
    stationary_endpoint hγ hpos U (fun _ ht => hU _ (hsub ht)),h₀,h.move hγ hpos]

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
