import FullKRF.PicComparisonDifferential
import FullKRF.PicComparisonCompact

/-! # Uniform smallness of the horizontal differential near a normal frame test -/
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

open Rigidity Einstein
namespace Comparison
variable {D : ∀ x : M, Rigidity.Operator (TangentSpace (𝓡 n) x)}

open Simons Simons.Reaction
open scoped RealInnerProductSpace
variable {P₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) x} {c : ℝ}
local notation "e₀" => stdOrthonormalBasis ℝ Eₙ
local notation "soV" => generators (innerₗ Eₙ)
local notation "Curv" => Rigidity.Operator Eₙ

open TensorNorm DualSlice
namespace Reference
variable {C : Reference G}
local notation "Test" => Curv →L[ℝ] ℝ


open Harnack.Local
local notation "Frames" => (Fin rnk → Eₙ)
local notation "Idx" => Fin rnk
variable {Y : Type*} [TopologicalSpace Y]

open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open TensorNabla TensorNorm
local notation "B₄" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 4
local notation "InChart" => (M × Frames)

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Geodesic.Equation
open Harnack.Jets
variable {γ : ℝ → M} {V : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) →
    ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "v₀" => mfderiv Iᵣ Iₙ γ 0 (1:ℝ)

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open TensorNabla.Regularity
local notation "Words" => (Fin 4 → Idx)
local notation "Row" => (Words → ℝ)
local notation "Rows" => (Idx → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1)
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯


open DifferentialGeometry.Geometry.Comparison.Variation
open Barrier
variable {B : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) →
    Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {k H : ℝ}

local notation "std" => Module.finBasis ℝ Curv
variable {p q : (Rigidity.Operator (EuclideanSpace ℝ (Fin n))) →L[ℝ] ℝ}
local notation "vec" P:max => (fun i => P (e₀ i))

open Harnack
def localBound (G : SmoothRiemannianMetric Iₙ M) (B : Rows) (X : Fin rnk → SmoothField Iₙ M)
    (x : M) (v : Idx → TangentSpace Iₙ x) := ∑ i, Barrier.coeff i * |diff G B x v (X i x)|

omit [SigmaCompactSpace M] in
theorem chart_bound (G : SmoothRiemannianMetric Iₙ M) (B : Rows) (x : M)
    {y : M} (v : Idx → TangentSpace Iₙ y) (w : Eₙ)
    (X : Fin rnk → SmoothField Iₙ M)
    (hX : ∀ i, X i y = tangentConstInChart (I := Iₙ) x ((Module.finBasis ℝ Eₙ) i) y) :
    |diff G B y v (tangentConstInChart (I := Iₙ) x w y)| ≤ localBound G B X y v * ‖w‖ := by
  let e := Module.finBasis ℝ Eₙ
  let T := (trivializationAt Eₙ (TangentSpace Iₙ : M → Type _) x).symmL ℝ y
  change |diff G B y v (T w)| ≤ _
  conv_lhs => rw [← e.sum_repr w]
  rw [map_sum,map_sum,localBound,Finset.sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  have hc : |e.repr w i| ≤ Barrier.coeff i * ‖w‖ := (e.coord i).toContinuousLinearMap.le_opNorm w
  rw [map_smul,map_smul,smul_eq_mul,abs_mul,hX]
  refine le_trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) ?_
  change Barrier.coeff i * ‖w‖ * |diff G B y v (T (e i))| ≤
    Barrier.coeff i * |diff G B y v (T (e i))| * ‖w‖
  exact le_of_eq (mul_right_comm _ _ _)


omit [SigmaCompactSpace M] in
theorem IsNormal.small [CompactSpace M] {ε : ℝ} (h : IsNormal G B x)
    (C : Reference G) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ v, C.Matches y v →
      ∀ w : Eₙ, |diff G B y v (tangentConstInChart (I := Iₙ) x w y)| ≤ ε * ‖w‖ := by
  let b := Module.finBasis ℝ Eₙ
  let e := trivializationAt Eₙ (TangentSpace Iₙ : M → Type _) x
  have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  let W (i : Fin rnk) := tangentConstInChart (I := Iₙ) x (b i)
  have hW (i : Fin rnk) : ∀ᶠ y in 𝓝 x, ContMDiffAt Iₙ (𝓡 n).tangent ∞ (T% (W i)) y := by
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    have hc := tangentConstInChart_contMDiffOn_baseSet (n := ∞) (I := Iₙ) x (b i)
    exact hc.contMDiffAt (e.open_baseSet.mem_nhds hy)
  choose X hX using fun i => Flat.localize (hW i)
  let F (y : M) (v : Idx → TangentSpace Iₙ y) := (y,localBound G B X y v)
  have hF : Observable (n := n) F := by
    intro Y
    exact continuous_fst.prodMk (continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (observable_diff G B (X i) Y).abs))
  let S := C.observations F ∩ {z : M × ℝ | ε ≤ z.2}
  have hc : IsCompact S := (C.observations_compact hF).inter_right
    (isClosed_le continuous_const continuous_snd)
  have hn : x ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨_,⟨⟨y,P,hP,rfl⟩,hle⟩,he⟩
    change y = x at he
    subst y
    change ε ≤ localBound G B X x (vec P) at hle
    exact hε.not_ge (by simpa [localBound,h.zero] using hle)
  filter_upwards [(hc.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn,
    eventually_all.mpr hX] with y hy hV
  rintro _ ⟨P,hP,rfl⟩ w
  refine (chart_bound G B x (vec P) w X hV).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
  by_contra! hu
  exact hy ⟨F y (vec P),⟨⟨y,P,hP,rfl⟩,hu.le⟩,rfl⟩

end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
