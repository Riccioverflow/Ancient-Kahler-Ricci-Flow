import FullKRF.PicBlock
import FullKRF.PicAxisBasis
import FullKRF.AxisUnique
import FullKRF.PicRicPair

/-! # Complex structures detected and transported by zero complex sectional curvature -/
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

open ComplexStructure
omit [SigmaCompactSpace M]

structure Twist (G : SmoothRiemannianMetric Iₙ M) {x : M} (P : TangentSpace Iₙ x →L[ℝ] TangentSpace Iₙ x) : Prop where
  square : ∀ a, P (P a) = -a
  null : ∀ a b, sec G (x := x) (a,P a) (b,P b) = 0

def AllNullRows (G : SmoothRiemannianMetric Iₙ M) : Prop :=
  ∀ x, NullRows G x

def UniqueTwist (G : SmoothRiemannianMetric Iₙ M) : Prop :=
  ∀ (x : M) (P Q : TangentSpace Iₙ x →L[ℝ] TangentSpace Iₙ x),
    Twist G (x := x) P → Twist G (x := x) Q → 3 ≤ n ∧ (Q = P ∨ Q = -P)

omit [T2Space M] in
theorem Twist.transport (hp : Twist G (x := x) P) (ha : PreservesZero G (x := x) (y := y) A) :
    Twist G (x := y) (TwoPlanes.carry (x := x) (y := y) A P) := by
  constructor
  · intro u
    obtain ⟨u,rfl⟩ := A.surjective u
    rw [carry_action,carry_action,hp.square,map_neg]
  intro u v
  obtain ⟨u,rfl⟩ := A.surjective u
  obtain ⟨v,rfl⟩ := A.surjective v
  rw [carry_action,carry_action]
  exact (ha.null (u,P u) (v,P v)).mpr (hp.null u v)

theorem Twist.compatible (hp : Twist G (x := x) P) (hr : AllNullRows G) :
    Compatible (paperRm G x) P.toLinearMap := by
  intro a b p q
  have hh := (paired_iff (Eternal.algebraic G x)).mpr (hr x _ _ (hp.null a b))
  exact neg_eq_iff_eq_neg.mp (hh p q).2.symm

theorem positive_rows (hw : ∀ y, PIC2 (paperRm G y)) (hp : HasPositiveSectionalCurvature G)
    (x : M) : Positive (paperRm G x) := by
  refine ⟨Eternal.algebraic G x,(hw x).plane (Eternal.algebraic G x),?_⟩
  intro a b hab
  have he := (Eternal.algebraic G x).anti_last a b b a
  rw [paperRm] at he
  linarith only [he,hp x a b hab]

theorem AllNullRows.unique (hr : AllNullRows G) (hp : ∀ y, Positive (paperRm G y)) (hd : 3 ≤ n) :
    UniqueTwist G := by
  intro x P Q hP hQ
  have hk : 3 ≤ Module.finrank ℝ (TangentSpace Iₙ x) := by
    change 3 ≤ rnk
    rwa [finrank_euclideanSpace_fin]
  refine ⟨hd,?_⟩
  rcases (hP.compatible hr).unique hP.square (hQ.compatible hr) hQ.square (hp x) hk with he|he
  · left; ext a; exact LinearMap.congr_fun he a
  · right; ext a; exact LinearMap.congr_fun he a

omit [T2Space M] in
theorem AllNullRows.seed (hr : AllNullRows G) (hp : Positive (paperRm G x)) (hd : n = 4)
    (hu : Balanced G u v) (hz : sec G u v = 0) : ∃ P : EndX, Twist G (x := x) P := by
  have hk : Module.finrank ℝ Tx = 4 := by
    change rnk = 4
    rwa [finrank_euclideanSpace_fin]
  have hh := (paired_iff hp.alg).mpr (hr x u v hz)
  obtain ⟨P,hs,hc⟩ := hh.graph hp.alg hk (hu.injective hp hh)
  refine ⟨LinearMap.toContinuousLinearMap P,hs,fun a b => ?_⟩
  have hm : Paired (paperRm G x) (a,P a) (b,P b) := by
    intro p q
    change paperRm G x a b p q = paperRm G x (P a) (P b) p q ∧
      paperRm G x a (P b) p q = -paperRm G x (P a) b p q
    rw [hc a (P b),hs,neg₂ hp.alg,hc a b,neg_neg,neg_neg]
    trivial
  exact congrArg Complex.re ((paired_iff hp.alg).mp hm (a,P a) (b,P b))

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
