import FullKRF.PicFloorContact
import KRFRank.RicciRange
import KRFRank.PairRangeOver
import FullKRF.ObcSign

/-! # The least Ricci to scalar ratio on a compact slice -/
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
namespace Deform

open Harnack.Local
variable [CompactSpace M]

def ratios (G : SmoothRiemannianMetric Iₙ M) : Set ℝ :=
  {r | ∃ x, ∃ a : TangentSpace Iₙ x, G.inner x a a = 1 ∧
    ricciTensor G x a a / metricScalarAt G x = r}

theorem ratios_compact (F : AncientFlow Iₙ M) (ht : t < 0)
    (hp : ∀ x, 0 < metricScalarAt (F.S.metric t) x) : IsCompact (ratios (F.S.metric t)) := by
  let V := fun (_ : ℝ) (x : M) (a _b : TangentSpace Iₙ x) =>
    ((F.S.metric t).inner x a a,ricciTensor (F.S.metric t) x a a / metricScalarAt (F.S.metric t) x)
  have hc : IsCompact (pairRangeOver F univ t t V) := by
    apply pairRangeOver_compact F isCompact_univ ht
    intro p τ m A B _ hm _ hA _
    have hs : ContinuousAt (fun q => metricScalarAt (F.S.metric t) (m q)) p :=
      (scalar_regular F ht (m p)).first.self_of_nhds.continuousAt.comp hm.continuousAt
    have hg := ip_cont F (τ := fun _ => t) continuous_const hm (fun _ => ht.le) hA hA
    have hr := ric_cont F (τ := fun _ => t) continuous_const hm (fun _ => ht.le) hA hA
    exact hg.prodMk (hr.div hs (hp _).ne')
  have hh := (hc.inter_right (isClosed_eq continuous_fst (continuous_const (y := (1:ℝ))))).image
    continuous_snd
  convert hh using 1
  ext r
  constructor
  · rintro ⟨y,a,ha,rfl⟩
    refine ⟨V t y a 0,⟨⟨t,⟨le_rfl,le_rfl⟩,y,mem_univ _,a,0,?_,rfl⟩,ha⟩,rfl⟩
    simp [weight,ha]
  rintro ⟨_,⟨⟨_,_,y,_,a,b,_,rfl⟩,ha⟩,rfl⟩
  exact ⟨y,a,ha,rfl⟩

omit [SigmaCompactSpace M] [CompactSpace M] in
theorem ratio_floor {r : ℝ} (h : ∀ x, 0 < metricScalarAt G x)
    (hm : ∀ z ∈ ratios G, r ≤ z) : floor G r := by
  intro x a
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨d,hd,hg⟩ := Orthogonal.exists_unit_scale G ha
  have hh := (le_div_iff₀ (h x)).mp (hm _ ⟨x,d • a,hg,rfl⟩)
  simp only [map_smul,smul_apply,smul_eq_mul] at hh hg
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  linear_combination hh + (r * metricScalarAt G x) * hg

theorem attained [Nonempty M] [NeZero n] (F : AncientFlow Iₙ M) (ht : t < 0)
    (hp : ∀ x, 0 < metricScalarAt (F.S.metric t) x) :
    ∃ r, floor (F.S.metric t) r ∧ ∃ x, ∃ a : TangentSpace Iₙ x, (F.S.metric t).inner x a a = 1 ∧
      ricciTensor (F.S.metric t) x a a = r * metricScalarAt (F.S.metric t) x := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨e,he⟩ := exists_orthonormal_basis (F.S.metric t) p
  let : NeZero (Module.finrank ℝ (TangentSpace Iₙ p)) :=
    ⟨by rw [show Module.finrank ℝ (TangentSpace Iₙ p) = n from finrank_euclideanSpace_fin]
        exact NeZero.ne _⟩
  have hn : (ratios (F.S.metric t)).Nonempty := ⟨_,p,e 0,by simp [he],rfl⟩
  obtain ⟨r,⟨x,a,ha,hr⟩,hm⟩ :=
    (ratios_compact F ht hp).exists_isMinOn hn continuous_id.continuousOn
  exact ⟨r,ratio_floor hp (fun _ hz => hm hz),x,a,ha,(div_eq_iff (hp x).ne').mp hr⟩

end Deform

end Isotropic

end Paper
end AncientKRF
end
