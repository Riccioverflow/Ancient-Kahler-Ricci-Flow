import FullKRF.PicParallelEnd
import FullKRF.AxisPair

/-! # A parallel compatible complex structure is orthogonal under positive real curvature -/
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

open ComplexStructure
omit [SigmaCompactSpace M]
theorem ParallelEnd.orthogonal (hl : ParallelEnd G J)
    (hs : Squares (J x)) (hc : Compatible (paperRm G x) (J x))
    (hp : Positive (paperRm G x)) (u v : Tx) :
    G.inner x (J x u) (J x v) = G.inner x u v := by
  obtain ⟨e,he⟩ := exists_orthonormal_basis G x
  let y := (∑ i, G.inner x (J x (e i)) v • e i) + J x v
  have hy (w : Tx) : G.inner x y w = G.inner x (J x w) v + G.inner x (J x v) w := by
    have h := congrArg (fun z => G.inner x (J x z) v) (orth_coordinates e he w)
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul] at h
    simp only [y,map_add,add_apply,map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul]
    rw [← h]
    exact congrArg (· + G.inner x (J x v) w) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  have hz (a b c : Tx) : paperRm G x a b c y = 0 := by
    have ha := hc c v a b
    rw [hp.alg.pair_swap (J x c) v,hp.alg.pair_swap c (J x v)] at ha
    simp only [paperRm,eq_inner_riem,hl.commute] at ha
    rw [paperRm,eq_inner_riem,hy,G.symm x _ v]
    linarith only [ha]
  have h₀ : y = 0 := by
    by_contra hn
    exact (hp.pos _ _ (hs.pair hn)).ne (hz _ _ _).symm
  have hh := hy (J x u)
  rw [h₀,map_zero,zero_apply,hs,map_neg,neg_apply,G.symm x (J x v)] at hh
  linarith only [hh]

end Deform

end Isotropic

end Paper
end AncientKRF
end
