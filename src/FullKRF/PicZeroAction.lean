import FullKRF.PicEigenPlane

/-! # Alternating forms annihilating the real zero planes are closed under commutator -/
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

open CurvatureTrace
omit [SigmaCompactSpace M]
local notation "Endₓ" => Module.End ℝ (TangentSpace Iₙ x)
local notation "Rₓ" => CurvatureTrace.operator G x
variable {A B : Module.End ℝ (TangentSpace (𝓡 n) x)}
namespace Jacobi

variable {a b : TangentSpace (𝓡 n) x}

def Kills (G : SmoothRiemannianMetric Iₙ M) (L : Endₓ) : Prop :=
  ∀ a b : Tx, paperRm G x a b a b = 0 → G.inner x (L a) b = 0

theorem Kills.in_image (h : Kills G A) (a : Tx) : ∃ z, block G a a z = A a := by
  apply image_of_orthogonal (self_diag G a)
  intro w hw
  rw [G.symm]
  apply h
  rw [← block_eval,hw,map_zero,zero_apply]

structure NullRelations (G : SmoothRiemannianMetric Iₙ M) (a b : Tx) : Prop where
  row : ∀ z w, paperRm G x a b z w = 0
  comm : Commute (block G a a) (block G a b)
  product : block G a a * block G b b = block G a b * block G a b

theorem NullRelations.intertwine (h : NullRelations G a b) (ha : Kills G A) :
    block G a a (A b) = block G a b (A a) := by
  apply joint (self_diag G a) (self_mixed h.row) h.comm
  intro r s w hr hs
  rw [self_diag G a,self_mixed h.row,hr,hs,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hh := ha _ _ (zero_eigenplane h.product hr hs)
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul] at hh
  exact sub_eq_zero.mp hh

theorem NullRelations.pairing (h : NullRelations G a b) (ha : Kills G A) (hb : Kills G B) :
    G.inner x (A a) (B b) = G.inner x (A b) (B a) := by
  obtain ⟨z,hz⟩ := ha.in_image a
  obtain ⟨w,hw⟩ := hb.in_image a
  have hc : block G a a (block G a b w) = block G a b (block G a a w) :=
    DFunLike.congr_fun h.comm.eq w
  rw [hw] at hc
  rw [← hz,self_diag G a,h.intertwine hb,← hc,← self_diag G a,hz,← self_mixed h.row,
    ← h.intertwine ha,self_diag G a,hw]

theorem NullRelations.bracket (h : NullRelations G a b) (ha : Kills G A) (hb : Kills G B)
    (sa : ∀ z w, G.inner x (A z) w = -G.inner x z (A w))
    (sb : ∀ z w, G.inner x (B z) w = -G.inner x z (B w)) :
    G.inner x ((A * B - B * A) a) b = 0 := by
  rw [LinearMap.sub_apply,mul_apply_eq_comp,mul_apply_eq_comp,map_sub,sub_apply,sa (B a) b,sb (A a) b,
    h.pairing hb ha,G.symm x (B b),sub_self]

end Jacobi

end Deform

end Isotropic

end Paper
end AncientKRF
end
