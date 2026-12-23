import FullKRF.PicBarrierDetect
import FullKRF.PicBarrierEntries
import KRFRank.NormalLineForm

/-! # Compactly supported normal covectors representing a prescribed pair -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Analysis.Calculus
open Harnack.Jets Harnack.Local
open TensorNabla TensorNabla.Regularity
local notation "TF₁" => Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Quad" => Fin 4 → Tensor0SField (𝕜 := ℝ) (I := Iₙ) (M := M) (n := ∞) 1
local notation "Fn" => C^∞⟮Iₙ,M;ℝ⟯
namespace Barrier

variable {B : Fin 4 → Tensor0SField (𝕜 := ℝ) (I := 𝓡 n) (M := M) (n := ∞) 1}
    {f : C^∞⟮𝓡 n,M;ℝ⟯} {K N C r ε a : ℝ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
omit [SigmaCompactSpace M]
theorem represent (G : SmoothRiemannianMetric Iₙ M) (u v : Cx) :
    ∃ B : Quad, Represents G B u v ∧ Normal G B x ∧ Supported B := by
  let L (i : Fin 4) : Tensor0SSpace 1 Iₙ x :=
    (continuousMultilinearCurryFin1 ℝ Eₙ ℝ).symm ((2:ℝ) • G.inner x (parts u v i))
  choose A ha hd using fun i => exists_section_with_value_and_covariantDerivative_zero
    ((metricCov G).multilinear 1) x (L i)
  let β := Classical.arbitrary (SmoothBumpFunction Iₙ x)
  let B : Quad := fun i => ⟨fun y => β y • A i y,β.contMDiff.smul_section (A i).contMDiff⟩
  have hag (i) : ∀ᶠ y in 𝓝 x, B i y = A i y := by
    filter_upwards [β.eventuallyEq_one] with y hy
    change β y • A i y = A i y
    rw [show β y = 1 from hy,one_smul]
  refine ⟨B,?_,?_,?_⟩
  · intro i w
    change B i x (fun _ => w) = _
    rw [(hag i).self_of_nhds,ha]
    rfl
  · intro i a w
    have he := ((metricCov G).multilinear 1).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (s := univ) (σ := fun y => B i y) (σ' := fun y => A i y)
      ((B i).contMDiff.contMDiffAt.mdifferentiableAt (by simp))
      ((A i).contMDiff.contMDiffAt.mdifferentiableAt (by simp)) univ_mem (hag i)
    have hv : vec2 (I := Iₙ) a w = Fin.cons a (fun _ => w) := by funext j; fin_cases j <;> rfl
    rw [hv,metricNabla0S_apply,totalNabla0SFun_apply_eq_multilinear]
    exact congrArg (fun C => (C a) (fun _ => w)) (he.trans (hd i))
  · refine ⟨tsupport (β : M → ℝ),β.hasCompactSupport,fun y hy p q => ?_⟩
    have hz (i) (w : TangentSpace Iₙ y) : readOne (B i) y w = 0 := by
      change (β y • A i y) (fun _ => w) = 0
      rw [image_eq_zero_of_notMem_tsupport hy,zero_smul]
      rfl
    rw [linear,hz,hz,hz,hz]
    ring

end Barrier

end Deform

end Isotropic

end Paper
end AncientKRF
end
