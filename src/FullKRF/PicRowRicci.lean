import FullKRF.PicRowSystem
import FullKRF.PicTwist
import FullKRF.SimonsRicciAlternative

/-! # Einstein value or a complex structure at a point with a proper curvature algebra -/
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
omit [SigmaCompactSpace M]

def ScalarRic (G : SmoothRiemannianMetric Iₙ M) (x : M) :=
  ∃ c : ℝ, ∀ v w : TangentSpace Iₙ x, ricciTensor G x v w = c * G.inner x v w

theorem negative (hs : Positive (paperRm G x)) (a b : Tx) (ha : a ≠ 0) (hb : b ≠ 0)
    (ho : G.inner x a b = 0) : G.inner x (operator G x a b a) b < 0 := by
  have hi : LinearIndependent ℝ ![a,b] := by
    refine linearIndependent_fin2.mpr ⟨hb,?_⟩
    intro c he
    change c • b = a at he
    have hh := G.pos x a ha
    conv_rhs at hh => arg 2; rw [← he]
    rw [map_smul,ho,smul_zero] at hh
    exact lt_irrefl _ hh
  have hh := hs.pos a b hi
  rw [paperRm,eq_inner_riem,neg_pos] at hh
  rw [G.symm]
  exact hh

theorem twist_of_commuting (hs : Positive (paperRm G x))
    {J : Module.End ℝ Tx} (hj : Squares J) (ha : CurvatureTrace.Skew (G.inner x).toBilinForm J)
    (hc : ∀ a b z, J (operator G x a b z) = operator G x a b (J z)) :
    ∃ P : EndX, Twist G (x := x) P := by
  have hk : Compatible (paperRm G x) J := by
    intro a b p q
    rw [hs.alg.pair_swap,hs.alg.pair_swap a (J b),paperRm,paperRm,eq_inner_riem,eq_inner_riem,
      neg_neg,neg_eq_iff_eq_neg]
    have hh : G.inner x (J b) (operator G x p q a) = -G.inner x b (J (operator G x p q a)) :=
      ha _ _
    rw [hc] at hh
    exact neg_eq_iff_eq_neg.mp hh.symm
  refine ⟨LinearMap.toContinuousLinearMap J,hj,fun a b => ?_⟩
  have hm : Paired (paperRm G x) (a,J a) (b,J b) := by
    intro p q
    change paperRm G x a b p q = paperRm G x (J a) (J b) p q ∧
      paperRm G x a (J b) p q = -paperRm G x (J a) b p q
    rw [hk a (J b),hj,neg₂ hs.alg,hk a b,neg_neg,neg_neg]
    trivial
  exact congrArg Complex.re ((paired_iff hs.alg).mp hm (a,J a) (b,J b))

theorem alternative (hs : Positive (paperRm G x))
    (hn : ¬ ∀ a b : Tx, rotation G a b ∈ algebra G x) :
    ScalarRic G x ∨ ∃ P : EndX, Twist G (x := x) P := by
  have alg := hs.alg
  let D := (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.tangentMetricData (I := Iₙ) G x).metric
  let : InnerProductSpace.Core Real Tx := D.toCore
  let : NormedAddCommGroup Tx :=
    @InnerProductSpace.Core.toNormedAddCommGroup Real Tx _ _ _ D.toCore
  let : InnerProductSpace Real Tx :=
    @InnerProductSpace.ofCore Real Tx _ _ _ D.toCore.toCore
  have ip (a b : Tx) : Inner.inner ℝ a b = G.inner x a b :=
    DifferentialGeometry.Geometry.Metric.MetricFiberData.toCore_inner D a b
  have hS : Simons.System (algebra G x) := by
    refine ⟨?_,fun _ _ ha hb => closed ha hb⟩
    intro A ha u v
    rw [ip,ip]
    exact ha.2.1 u v
  have hR : Simons.Curvature (algebra G x) (operator G x) := by
    refine ⟨generator G x,anti G x,cyclic G x,?_⟩
    intro u v z w
    rw [ip,ip,G.symm x _ w,G.symm x _ v]
    have he := alg.pair_swap u v z w
    rw [paperRm,paperRm,eq_inner_riem,eq_inner_riem] at he
    exact neg_injective he
  have hp : Simons.SectionPositive (operator G x) := by
    intro a b ha hb ho
    rw [ip] at ho ⊢
    exact negative hs a b ha hb ho
  let E := stdOrthonormalBasis ℝ Tx
  rcases hR.ricci_alternative hS hp E with ⟨r,he⟩|ht|⟨J,hj,hk,hc⟩
  · left
    refine ⟨r,fun a b => ?_⟩
    have ho : ∀ i j, G.inner x (E.toBasis i) (E.toBasis j) = if i = j then 1 else 0 := by
      intro i j
      rw [← ip]
      exact orthonormal_iff_ite.mp E.orthonormal i j
    rw [← real_trace (E := E.toBasis) ho]
    have hh := congrArg (fun z => G.inner x z b) (LinearMap.congr_fun he a)
    simp only [Simons.ric_apply,map_sum,sum_apply,LinearMap.smul_apply,one_apply_eq_self,
      map_smul,smul_apply,smul_eq_mul] at hh
    refine Eq.trans ?_ hh
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [alg.anti_last,paperRm,neg_neg,eq_inner_riem,G.symm x b]
    rfl
  · exfalso
    apply hn
    intro a b
    have he : rotation G a b = Simons.turn a b := by
      apply LinearMap.ext
      intro z
      rw [Simons.turn_apply,ip,ip]
      rfl
    rw [he]
    exact ht a b
  right
  apply twist_of_commuting hs (J := J) hj _ (fun a b => hc _ (generator G x a b))
  intro a b
  have he := hk a b
  rw [ip,ip] at he
  exact he

end Rows

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
