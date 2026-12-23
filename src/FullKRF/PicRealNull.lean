import FullKRF.PicFlowNull
import FullKRF.SoulObstruction

/-! # A whole real curvature row vanishes on every negative slice of a noncompact Type-I solution -/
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

omit [SigmaCompactSpace M] in
theorem real_sec (G : SmoothRiemannianMetric Iₙ M) (u v : Tx) :
    sec G (u,0) (v,0) = paperRm G x u v u v := by
  have h := Eternal.algebraic G x
  simp [sec,extendCurvature,extendPair,starVec,zero₁ h,zero₂ h,zero₃ h,zero₄ h]

theorem real_flow_null [NeZero n] (h : WeakPIC2 F) (ht : t < 0)
    {a b : TangentSpace Iₙ x} (hz : paperRm (gₜ) x a b a b = 0) (c d : Tx) :
    paperRm (gₜ) x a b c d = 0 := by
  have hh := flow_null h ht ((real_sec (gₜ) a b).trans hz) (c,0) (d,0)
  have ha := Eternal.algebraic (gₜ) x
  simpa [first_pair ha,starVec,extendPair,zero₁ ha,zero₂ ha] using hh

theorem noncompact_null_row [ConnectedSpace M] [NoncompactSpace M]
    (h : RealKappa F κ) (hi : F.IsTypeI) (hn : Nonflat F)
    (ht : t < 0) : ∃ (x : M) (a b : TangentSpace Iₙ x),
      0 < (F.S.metric t).inner x a a * (F.S.metric t).inner x b b -
        ((F.S.metric t).inner x a b) ^ 2 ∧
      ∀ c, riemannOp (leviCivitaConnection (F.S.metric t)) x a b c = 0 := by
  have hd := hn.two_le
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x,a,b,hg,he⟩ := h.null_plane hi hn ht.le
  have ha := Eternal.algebraic (gₜ) x
  have hz : paperRm (gₜ) x a b a b = 0 := by
    rw [ha.anti_last]
    change - - F.S.rm04 t x (vec4 a b b a) = 0
    rw [he,neg_neg]
  refine ⟨x,a,b,hg,fun c => ?_⟩
  apply inner_ext_at (gₜ) x
  intro d
  have hh := real_flow_null h.pic ht hz c d
  rw [paperRm,eq_inner_riem,neg_eq_zero] at hh
  rw [(gₜ).symm x _ d,map_zero]
  exact hh

end Deform

end Isotropic

end Paper
end AncientKRF
end
