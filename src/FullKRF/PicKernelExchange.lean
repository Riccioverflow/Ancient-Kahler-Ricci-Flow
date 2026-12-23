import FullKRF.PicKernelMirror
import FullKRF.RealFixedPositive

/-! # Every prescribed null line gives an exchange and remains null at all later times -/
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

theorem kernel_exchange (h : RealKappa F κ) (ht : t < 0) (hd : 2 ≤ n)
    {v : Tx} (hv : v ≠ 0) (hk : v ∈ (ricciSharp (gₜ) x).ker) :
    ∃ m : M → M → M, Realized (gₜ) m ∧ OntoLine (gₜ) (x := x) (coordEnd m x) v := by
  obtain ⟨P,hP⟩ := kernel_projector (h.pic t ht.le x) hk
  obtain ⟨Y,he,hY⟩ := h.pic.extends_kernel ht x v hk
  have hp : ParallelNull (gₜ) := by
    intro γ hγ b hb
    exact flow_parallel_null h.pic ht hγ hb
  have hx : OntoLine (gₜ) (x := x) P (Y x) := by rwa [he]
  have hc := F.complete t ht.le
  obtain ⟨L,hm,hL⟩ := line_reflects hc hp (flow_algebra h.pic ht) hY hx
  have h₁ : (mirror (gₜ) L).reflect x v = (1:ℝ) • v := by
    rw [mirror_apply,hL,(hP.2 _).mpr ⟨1,one_smul ℝ v⟩]
    module
  have hn : ∃ w : Tx, P w ≠ w := by
    by_contra! hh
    let W := Submodule.span ℝ ({v} : Set Tx)
    have heq : W = ⊤ := top_unique fun w _ =>
      Submodule.mem_span_singleton.mpr ((hP.2 _).mp (hh w))
    have he' : Module.finrank ℝ W = 1 := finrank_span_singleton hv
    rw [heq,finrank_top,show Module.finrank ℝ Tx = n from finrank_euclideanSpace_fin] at he'
    omega
  obtain ⟨w,hw⟩ := hn
  have hw' : w - P w ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  have h₂ : (mirror (gₜ) L).reflect x (w - P w) = (-1:ℝ) • (w - P w) := by
    rw [mirror_apply,hL,map_sub,hP.1.idem,sub_self,smul_zero,zero_sub,neg_one_smul]
  obtain ⟨k,hk',ha⟩ := hm.rank hc (by norm_num : (1:ℝ)*1=1) hv h₁
  obtain ⟨l,hl,hb⟩ := hm.rank hc (by norm_num : (-1:ℝ)*(-1)=1) hw' h₂
  obtain ⟨m,hM⟩ := h.metric_product_of_parallel ht.le hm.parallel
  refine ⟨m,⟨_,k,l,hk',hl,ha,hb,hM⟩,?_⟩
  have hQ : (coordEnd (n := n) m x : EndX) = P := by
    apply ContinuousLinearMap.ext
    intro z'
    let z : Tx := z'
    refine (hM.differential x z').trans ?_
    change (2:ℝ)⁻¹ • (z + (1:ℝ) • ((2:ℝ) • L x z - z)) = P z
    rw [hL]
    module
  exact hQ.symm ▸ hP

theorem line_later (h : RealKappa F κ) (hst : s ≤ t) (ht : t ≤ 0)
    {m : M → M → M} (hm : Realized (F.S.metric s) m)
    {v : Tx} (hp : OntoLine (F.S.metric s) (x := x) (coordEnd m x) v) :
    OntoLine (gₜ) (x := x) (coordEnd m x) v :=
  ⟨hm.block (hm.law.uniform_later h.bounded hst ht hm.iso) x,hp.2⟩

theorem kernel_mono (h : RealKappa F κ) (hd : 2 ≤ n) (hs : s < 0)
    (hst : s ≤ t) (ht : t ≤ 0) (x : M) :
    (ricciSharp (F.S.metric s) x).ker ≤ (ricciSharp (gₜ) x).ker := by
  intro v hv
  by_cases h₀ : v = 0
  · rw [h₀]; exact Submodule.zero_mem _
  obtain ⟨m,hm,hp⟩ := kernel_exchange h hs hd h₀ hv
  exact (line_later h hst ht hm hp).null (h.pic t ht x)

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
