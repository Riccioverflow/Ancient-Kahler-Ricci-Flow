import FullKRF.PicKernelExchange

/-! # Stabilization of the kernel in the past and a fixed line exchange -/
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

open Rectangles
variable [SimplyConnectedSpace M] [NeZero n]

theorem kernel_stable (h : RealKappa F κ) (hd : 2 ≤ n) (x : M) :
    ∃ a < (0:ℝ), ∀ b ≤ a, (ricciSharp (F.S.metric b) x).ker =
      (ricciSharp (F.S.metric a) x).ker := by
  classical
  let K (s : ℝ) := (ricciSharp (F.S.metric s) x).ker
  have he : ∃ d : ℕ, ∃ r < (0:ℝ), Module.finrank ℝ (K r) = d :=
    ⟨_,-1,by norm_num,rfl⟩
  obtain ⟨a,ha,hdim⟩ := Nat.find_spec he
  refine ⟨a,ha,fun b hb => Submodule.eq_of_le_of_finrank_le
    (kernel_mono h hd (hb.trans_lt ha) hb ha.le x) ?_⟩
  change Module.finrank ℝ (K a) ≤ Module.finrank ℝ (K b)
  rw [hdim]
  exact Nat.find_min' he ⟨b,hb.trans_lt ha,rfl⟩

theorem fixed_line (h : RealKappa F κ) (hd : 2 ≤ n) (ht : t < 0) {v : Tx}
    (hv : v ≠ 0) (hk : ∀ r ≤ t, v ∈ (ricciSharp (F.S.metric r) x).ker) :
    ∃ m, Rectangles.Fixed F m := by
  obtain ⟨m,hm,hp⟩ := kernel_exchange h ht hd hv (hk t le_rfl)
  refine ⟨m,⟨t,ht.le,hm⟩,fun b hb => ?_⟩
  rcases le_total t b with htb | hbt
  · exact hm.law.uniform_later h.bounded htb hb hm.iso
  obtain ⟨l,hl,hq⟩ := kernel_exchange h (hbt.trans_lt ht) hd hv (hk b hbt)
  have he := (line_later h hbt ht.le hl hq).unique hp
  have ee : l = m := hl.law.eq_of_coordEnd hm.law
    (hl.law.uniform_later h.bounded hbt ht.le hl.iso) hm.iso (p := x) he
  rw [← ee]
  exact hl.iso

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
