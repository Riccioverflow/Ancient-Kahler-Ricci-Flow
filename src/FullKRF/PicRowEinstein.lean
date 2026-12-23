import FullKRF.PicRowProper
import FullKRF.PicRowRicci
import FullKRF.PicTwistKahler
import FullKRF.PicEinstein
import FullKRF.PicStrict

/-! # The global Einstein or Kähler alternative in arbitrary dimension -/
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
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open RicciIdentity.Tensor0S
variable {k : ℕ}
    {B : Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) (k+2)}
    {r : Fin k → TangentSpace (𝓡 n) x}
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞)

namespace Rows


open ComplexStructure
variable [SimplyConnectedSpace M] [CompactSpace M]

theorem scalar_or_kahler (hc : RiemannianMetricComplete G)
    (hp : ParallelNull G) (hr : AllNullRows G)
    (hw : ∀ y, PIC2 (paperRm G y)) (ha : HasPositiveSectionalCurvature G)
    (hd : 3 ≤ n) (hu : Balanced G u v) (hz : sec G u v = 0) :
    (∀ y, ScalarRic G y) ∨ ∃ J, IsKahler G J := by
  let : NeZero n := ⟨by omega⟩
  have hs := positive_rows hw ha
  by_cases h : ∀ y, ScalarRic G y
  · exact Or.inl h
  push Not at h
  obtain ⟨y,hy⟩ := h
  obtain ⟨a,b,hb,he⟩ := hp.everywhere hc hu hz y
  obtain ⟨P,hP⟩ := (alternative (hs y) (proper hp hr (hs y) hb he)).resolve_left hy
  obtain ⟨J,hJ,_⟩ := kahler_of_twist hc hp hr hs hd hP
  exact Or.inr ⟨J,hJ⟩

omit [SigmaCompactSpace M] [CompactSpace M] [SimplyConnectedSpace M] in
theorem ScalarRic.value (h : ScalarRic G x) (hd : n ≠ 0) (v w : Tx) :
    ricciTensor G x v w = (metricScalarAt G x / n) * G.inner x v w := by
  obtain ⟨r,hr⟩ := h
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast hd
  obtain ⟨E,he⟩ := exists_orthonormal_basis G x
  rw [metricScalarAt_eq_sum_ricciTensor_orthonormal G E he]
  simp only [hr,he,ite_true,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    show Module.finrank ℝ Tx = n from finrank_euclideanSpace_fin,nsmul_eq_mul,mul_div_cancel_left₀ _ hn]

theorem einstein_or_kahler (hc : RiemannianMetricComplete G)
    (hp : ParallelNull G) (hr : AllNullRows G)
    (hw : ∀ y, PIC2 (paperRm G y)) (ha : HasPositiveSectionalCurvature G)
    (hd : 3 ≤ n) (h : ¬ StrictPIC2 G) :
    (∃ c : ℝ, ∀ (y : M) (v w : TangentSpace Iₙ y), ricciTensor G y v w = c * G.inner y v w) ∨
    ∃ J, IsKahler G J := by
  let : NeZero n := ⟨by omega⟩
  unfold StrictPIC2 at h
  push Not at h
  obtain ⟨x,u,v,hu,hv⟩ := h
  rcases scalar_or_kahler hc hp hr hw ha hd hu (hv.antisymm (sec_nonneg (hw x) u v)) with hh|hk
  · have hf : Deform.floor G (1/n) := by
      intro y w
      rw [(hh y).value (by omega),div_mul_eq_mul_div,one_mul]
    obtain ⟨R,hR⟩ := hf.constant (fun y => (hw y).ricci y) (by omega)
    exact Or.inl ⟨R/n,fun y a b => by rw [(hh y).value (by omega),hR]⟩
  exact Or.inr hk

end Rows

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
