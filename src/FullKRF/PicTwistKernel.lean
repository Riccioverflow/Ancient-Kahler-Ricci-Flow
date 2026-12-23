import FullKRF.PicTwistTime

/-! # The complex structures belong to a one-dimensional kernel of curvature equations -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.TensorField.Coordinates
open ComplexStructure
namespace FixedTwist
local notation "𝕁" => J x
local notation "𝕋" => paperRm G x

open DifferentialGeometry.RicciFlow

def law (F : AncientFlow Iₙ M) (x : M)
    (i : TangentSpace Iₙ x × TangentSpace Iₙ x × TangentSpace Iₙ x × TangentSpace Iₙ x)
    (t : ℝ) : (TangentSpace Iₙ x →L[ℝ] TangentSpace Iₙ x) →ₗ[ℝ] ℝ where
  toFun A := paperRm (F.S.metric t) x (A i.1) i.2.1 i.2.2.1 i.2.2.2 +
    paperRm (F.S.metric t) x i.1 (A i.2.1) i.2.2.1 i.2.2.2
  map_add' A B := by
    have h := Eternal.algebraic (F.S.metric t) x
    simp only [add_apply,h.add_left,h.add_two]
    ring
  map_smul' c A := by
    have h := Eternal.algebraic (F.S.metric t) x
    simp only [smul_apply,h.smul_left,h.anti_first i.1,
      RingHom.id_apply,smul_eq_mul]
    ring

theorem law_zero {A : EndX} (hh : ∀ i, law F x i t A = 0) :
    Compatible (paperRm (gₜ) x) A.toLinearMap := by
  intro a b c d
  exact eq_neg_of_add_eq_zero_left (hh (a,b,c,d))

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {T : V → V → V → V → ℝ} {P Q : Module.End ℝ V}

theorem multiple (hp : Compatible T P) (hs : Squares P) (hq : Compatible T Q)
    (h : Positive T) (hd : 3 ≤ Module.finrank ℝ V) : ∃ c : ℝ, Q = c • P := by
  have he (x y u v : V) : T (P.comp Q x) y u v = T x (P.comp Q y) u v := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,hp (Q x),hq x,
      hp.commute hs hq h hd y,neg_neg]
  obtain ⟨s,hs'⟩ := h.scalar he
  have hv (x : V) : Q x = (-s) • P x := by
    have hh := congrArg P (hs' x)
    rw [LinearMap.comp_apply,hs,map_smul] at hh
    rw [neg_smul,← hh,neg_neg]
  exact ⟨-s,LinearMap.ext hv⟩

end

theorem law_cont (F : AncientFlow Iₙ M) (x : M) (ht : t < 0)
    (i : TangentSpace Iₙ x × TangentSpace Iₙ x × TangentSpace Iₙ x × TangentSpace Iₙ x)
    (A : TangentSpace Iₙ x →L[ℝ] TangentSpace Iₙ x) :
    ContinuousAt (fun s => law F x i s A) t := by
  have hh (a b c d : TangentSpace Iₙ x) :
      ContinuousAt (fun s => paperRm (F.S.metric s) x a b c d) t :=
    (riemann_hasDerivAt_of_solution F.S F.onPast ⟨t,ht⟩ x (vec4 a b c d)).neg.continuousAt
  exact (hh (A i.1) _ _ _).add (hh _ (A i.2.1) _ _)

end FixedTwist

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
