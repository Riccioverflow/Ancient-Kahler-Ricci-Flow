import FullKRF.PicComparisonBest
import FullKRF.PicComparisonDifferential
import FullKRF.PicBarrierForm

/-! # Detection of zero support by equality in a normal frame test -/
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

def DualTo (G : SmoothRiemannianMetric Iₙ M) (B : Rows) (x : M)
    (v : Idx → TangentSpace Iₙ x) : Prop :=
  ∀ i w, readOne (B i) x w = G.inner x (v i) w

variable {v u' : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → TangentSpace (𝓡 n) x}

omit [SigmaCompactSpace M] in
theorem dual_to (G : SmoothRiemannianMetric Iₙ M) (x : M) (v : Idx → TangentSpace Iₙ x) :
    ∃ B : Rows, DualTo G B x v ∧ IsNormal G B x := by
  let L (i : Idx) : Tensor0SSpace 1 Iₙ x :=
    (continuousMultilinearCurryFin1 ℝ Eₙ ℝ).symm (G.inner x (v i))
  choose A ha hd using fun i => exists_section_with_value_and_covariantDerivative_zero
    ((metricCov G).multilinear 1) x (L i)
  refine ⟨A,?_,?_⟩
  · intro i w
    change A i x (fun _ => w) = _
    rw [ha]
    rfl
  intro i a w
  have hv : vec2 (I := Iₙ) a w = Fin.cons a (fun _ => w) := by funext j; fin_cases j <;> rfl
  rw [hv,metricNabla0S_apply,totalNabla0SFun_apply_eq_multilinear]
  exact congrArg (fun D => (D a) (fun _ => w)) (hd i)

omit [SigmaCompactSpace M] in
theorem Matches.unit (hv : C.Matches x v) (i : Idx) : G.inner x (v i) (v i) = 1 := by
  obtain ⟨P,hP,rfl⟩ := hv
  exact (hP.1.orth i i).trans (ite_eq_left rfl)

omit [SigmaCompactSpace M] in
theorem DualTo.deficit (h : DualTo G B x v) (hv : C.Matches x v) (hu : C.Matches x u') :
    2 * (1 - weight B p x u' q) =
      (∑ i, G.inner x (v i - u' i) (v i - u' i)) - 2 * penalty std p q := by
  have he (i : Idx) : G.inner x (v i - u' i) (v i - u' i) =
      2 - 2 * readOne (B i) x (u' i) := by
    simp only [map_sub,sub_apply,h i,hv.unit,hu.unit,G.symm x (u' i) (v i)]
    ring
  simp only [weight,pairing,he,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
  ring

theorem DualTo.detect [CompactSpace M] [NeZero n] (h : DualTo G B x v)
    (hv : C.Matches x v) (p : Test) : C.ZeroAt x v p ↔ 1 ≤ C.best B p x := by
  constructor
  · intro hz
    apply le_trans _ (hz.le_best B p)
    have he := h.deficit (p := p) (q := p) hv hv
    simp only [sub_self,map_zero,Finset.sum_const_zero,
      (penalty_eq std p p).mpr rfl] at he
    linarith
  intro hl
  rcases C.best_cases B p x with he|⟨u,q,hu,he⟩
  · linarith
  have hd := h.deficit (p := p) (q := q) hv hu.1
  have hn := penalty_nonpos std p q
  have hs : (∑ i, G.inner x (v i - u i) (v i - u i)) = 0 := by
    refine le_antisymm (by linarith only [hd,hl,he,hn]) ?_
    exact Finset.sum_nonneg fun i _ => norm_nonneg' G _
  have heq : q = p := (penalty_eq std p q).mp (by linarith only [hd,hl,he,hn,hs])
  have hvu : v = u := by
    funext i
    apply sub_eq_zero.mp
    by_contra hh
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun i => G.inner x (v i - u i) (v i - u i)) (fun _ _ => norm_nonneg' G _)).mp
      hs i (Finset.mem_univ i)
    exact (G.pos x _ hh).ne hi.symm
  rwa [hvu,← heq]

end Reference

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
