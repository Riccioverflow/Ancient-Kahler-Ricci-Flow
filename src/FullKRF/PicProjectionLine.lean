import FullKRF.RealRicciSlice
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule

/-! # Parallel fields, line projections and their Ricci-null directions -/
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

variable {Y : SmoothField (𝓡 n) M}

omit [SigmaCompactSpace M] in
theorem parallel_field_move (hp : ParallelField G Y) (hγ : ContMDiff Iᵣ Iₙ ∞ γ) (hb : 0 < b) :
    parallelTransportLinearEquivOnIcc G γ (hγ.of_le (by decide)) hb (Y (γ 0)) = Y (γ b) := by
  symm
  apply stationary_endpoint hγ hb (fun r => Y (γ r))
  intro r _
  refine ⟨chartRepAt_restrict_differentiableAt (hγ.of_le (by simp)) Y
    (Y.contMDiff.of_le (by simp)) r,?_⟩
  rw [Covariant.covDerivAlong_restrict_eq_leviCivita G γ Y r hγ Y.mdifferentiableAt]
  exact hp _ _

theorem line_between [NeZero n] [ConnectedSpace M]
    (hc : RiemannianMetricComplete G) (h : ParallelNull G) (hp : ParallelField G Y)
    (x y : M) : ∃ A : TangentSpace Iₙ x ≃ₗ[ℝ] TangentSpace Iₙ y,
      PreservesZero G A ∧ A (Y x) = Y y := by
  obtain ⟨γ,hγ,h₀,h₁⟩ := join_points hc x y
  subst x
  subst y
  exact ⟨_,h hγ zero_lt_one,parallel_field_move hp hγ zero_lt_one⟩

omit [SigmaCompactSpace M]
def OntoLine (G : SmoothRiemannianMetric Iₙ M) {x : M}
    (P : TangentSpace Iₙ x →L[ℝ] TangentSpace Iₙ x) (v : TangentSpace Iₙ x) : Prop :=
  Block G (x := x) P ∧ ∀ w, P w = w ↔ ∃ c : ℝ, c • v = w

theorem OntoLine.transport {v : Tx} (hp : OntoLine G (x := x) P v) (ha : PreservesZero G A) :
    OntoLine G (x := y) (carry A P) (A v) := by
  refine ⟨hp.1.transport ha,fun w => ?_⟩
  obtain ⟨u,rfl⟩ := A.surjective w
  rw [carry_action,A.injective.eq_iff,hp.2]
  exact exists_congr fun c => by rw [← map_smul,A.injective.eq_iff]

omit [T2Space M] in
theorem OntoLine.unique {v : Tx} (hp : OntoLine G (x := x) P v)
    (hq : OntoLine G (x := x) Q v) : P = Q := by
  have hu (z) : P (Q z) = Q z := (hp.2 _).mpr ((hq.2 _).mp (hq.1.idem _))
  have hv (z) : Q (P z) = P z := (hq.2 _).mpr ((hp.2 _).mp (hp.1.idem _))
  ext z
  apply inner_ext_at G x
  intro w
  rw [← hv z,hq.1.symm,hp.1.symm,hu,← hq.1.symm]

theorem OntoLine.null {v : Tx} (hp : OntoLine G (x := x) P v) (h : PIC2 (paperRm G x)) :
    v ∈ (ricciSharp G x).ker := by
  apply (ker_planes h v).mpr
  intro w
  have he := (hp.2 v).mpr ⟨1,one_smul ℝ v⟩
  obtain ⟨c,hc⟩ := (hp.2 _).mp (hp.1.idem w)
  have hm := hp.1.mixed v w
  have ha := Eternal.algebraic G x
  have z (q) : paperRm G x v v v q = 0 := by
    linarith only [ha.anti_first v v v q]
  rw [he,← hc,sub_eq_add_neg,ha.add_two,Isotropic.neg₂ ha,
    ha.anti_first v (c • v),ha.smul_left,z,mul_zero,neg_zero,neg_zero,add_zero,
    ha.pair_swap,ha.add_two,Isotropic.neg₂ ha,
    ha.anti_first v (c • v),ha.smul_left,z,mul_zero,neg_zero,neg_zero,add_zero] at hm
  exact hm

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
