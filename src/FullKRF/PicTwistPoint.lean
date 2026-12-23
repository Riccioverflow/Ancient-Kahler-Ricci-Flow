import FullKRF.PicTwistKernel
import FullKRF.ConstantKernel

/-! # Constancy up to sign at each spatial point throughout an interval of Kähler slices -/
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

variable [CompactSpace M]

theorem agree (hd : 3 ≤ n) (h : WeakPIC2 F) (hb : b < 0)
    (hp : ∀ s < b, HasPositiveSectionalCurvature (F.S.metric s))
    (K : ℝ → TangentJ Iₙ M) (hk : ∀ s < b, IsKahler (F.S.metric s) (K s))
    (ht : t < b) (hs : s < b) (x : M) : K s x = K t x ∨ K s x = -K t x := by
  let : NeZero n := ⟨by omega⟩
  have hn : 3 ≤ Module.finrank ℝ (TangentSpace Iₙ x) := by
    change 3 ≤ rnk
    rwa [finrank_euclideanSpace_fin]
  let : Nontrivial (TangentSpace Iₙ x) := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  let u (r : ℝ) := (K r x).toContinuousLinearMap
  have ha (r : ℝ) (hr : r < b) :
      Compatible (paperRm (F.S.metric r) x) (K r x) := ((hk r hr).identities x).moveJ
  have ht' (r : ℝ) (hr : r ∈ Iio b) : r < 0 := lt_trans hr hb
  have hu (r : ℝ) (hr : r ∈ Iio b) : u r ≠ 0 ∧ ∀ i, law F x i r (u r) = 0 := by
    constructor
    · intro he
      obtain ⟨v,hv⟩ := exists_ne (0 : TangentSpace Iₙ x)
      have hz : u r (K r x v) = -v := (hk r hr).square x v
      rw [he,zero_apply,zero_eq_neg] at hz
      exact hv hz
    rintro ⟨a,c,d,e⟩
    exact add_eq_zero_iff_eq_neg.mpr (ha r hr a c d e)
  have hh (r : ℝ) (hr : r ∈ Iio b) (A : TangentSpace Iₙ x →L[ℝ] TangentSpace Iₙ x)
      (hA : ∀ i, law F x i r A = 0) : ∃ c : ℝ, A = c • u r := by
    obtain ⟨c,hc⟩ := multiple (ha r hr) ((hk r hr).square x) (law_zero hA)
      (positive_rows (h r (ht' r hr).le) (hp r hr) x) hn
    exact ⟨c,ContinuousLinearMap.ext (fun v => LinearMap.congr_fun hc v)⟩
  have hD (r : ℝ) (hr : r ∈ Iio b) (i) :
      HasDerivAt (fun q => law F x i q (u r)) 0 r :=
    time_skew h (ht' r hr) (hk r hr) i.1 i.2.1 i.2.2.1 i.2.2.2
  obtain ⟨c,hc⟩ := ConstantLine.constant (L := law F x) (u := u) isOpen_Iio isPreconnected_Iio
    (fun r hr => law_cont F x (ht' r hr)) hu hh hD ht hs
  have he (v : TangentSpace Iₙ x) : K s x v = c • K t x v := congrArg (fun A : TangentSpace Iₙ x →L[ℝ] TangentSpace Iₙ x => A v) hc
  obtain ⟨v,hv⟩ := exists_ne (0 : TangentSpace Iₙ x)
  have hq := (hk s hs).square x v
  rw [he,he v,map_smul,(hk t ht).square,smul_smul,smul_neg,neg_inj] at hq
  have hc' : c^2 = 1 := by
    rw [pow_two]
    exact (smul_left_injective ℝ hv) (hq.trans (one_smul ℝ v).symm)
  rcases sq_eq_one_iff.mp hc' with h₁|h₁
  · left; ext y; simp [he,h₁]
  · right; ext y; simp [he,h₁]

end FixedTwist

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
