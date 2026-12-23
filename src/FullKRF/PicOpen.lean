import FullKRF.PicReadings

/-! # Persistence of strict inequalities for all complex two-planes -/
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

omit [SigmaCompactSpace M]

theorem closed_holds (G : SmoothRiemannianMetric Iₙ M) : IsClosed {s | Holds G s} := by
  simp only [Holds,Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun u => isClosed_iInter fun v =>
    isClosed_iInter fun _ => isClosed_le continuous_const ?_
  unfold pinch
  fun_prop

theorem closed_floor (G : SmoothRiemannianMetric Iₙ M) : IsClosed {s | floor G s} := by
  simp only [floor,Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun a => isClosed_le ?_ continuous_const
  fun_prop

def Strict (G : SmoothRiemannianMetric Iₙ M) (s : ℝ) :=
  ∀ y : M, ∀ u v : TangentSpace Iₙ y × TangentSpace Iₙ y, Balanced G u v → 0 < pinch G s u v

theorem Strict.holds (h : Strict G s) : Holds G s :=
  fun y u v h' => (h y u v h').le

theorem Strict.extend (h : Strict G s) (hc : IsCompact (planes G)) (hb : s < b) :
    ∃ q ∈ Ioo s b, Holds G q := by
  let f : ℝ × ℝ × ℝ × ℝ → ℝ := fun p =>
    p.2.1 - p.1 * p.2.2.1 + p.1^2 * p.2.2.2
  have hf : Continuous f := by unfold f; fun_prop
  let K := (Icc s b ×ˢ planes G) ∩ {p | f p ≤ 0}
  have hk : IsCompact K :=
    (isCompact_Icc.prod hc).inter_right (isClosed_le hf continuous_const)
  have hn : s ∉ Prod.fst '' K := by
    rintro ⟨⟨a,p⟩,⟨⟨_,hp⟩,hle⟩,he⟩
    change a = s at he
    subst a
    change p ∈ planes G at hp
    obtain ⟨y,u,v,hu,rfl⟩ := hp
    exact (h y u v hu).not_ge hle
  have he := (hk.image continuous_fst).isClosed.isOpen_compl.mem_nhds hn
  have ht : Ioo s b ∈ 𝓝[>] s := Ioo_mem_nhdsGT hb
  obtain ⟨q,hq,hnq⟩ := Filter.nonempty_of_mem (inter_mem ht (mem_nhdsWithin_of_mem_nhds he))
  refine ⟨q,hq,?_⟩
  intro y u v hu
  by_contra! hlt
  apply hnq
  exact ⟨(q,sec G u v,rho G u+rho G v,metricScalarAt G y),
    ⟨⟨⟨hq.1.le,hq.2.le⟩,⟨y,u,v,hu,rfl⟩⟩,hlt.le⟩,rfl⟩

end Deform

end Isotropic

end Paper
end AncientKRF
end
