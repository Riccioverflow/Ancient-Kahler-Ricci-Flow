import KRFRank.HolRange
import KRFRank.PairBasis
import KRFRank.PairRange

/-! # A maximum of the Ricci tensor on a compact slice -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace TwoPlanes
open Harnack.Local
open Harnack Harnack.Jets
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Connection.TensorNabla.Tensor0S.Algebra
open TensorNabla
local notation "TF" => Tensor0SField (I := I) (M := M) (n := ∞)
open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.Family

variable {x : M} {u v : TangentSpace I x}

set_option maxHeartbeats 1450000

set_option backward.isDefEq.respectTransparency false

variable [SigmaCompactSpace M] {F : AncientFlow I M}



def ricBilin (g : SmoothRiemannianMetric I M) (x : M) : Form (TangentSpace I x) :=
  LinearMap.mk₂ ℝ (fun v w => ricciTensor g x v w)
    (fun u v w => by simp) (fun a v w => by simp) (fun v u w => by simp) (fun v a w => by simp)

theorem ric_cont {P : Type*} [TopologicalSpace P] {z : P} {b : P → M} {τ : P → ℝ}
    {w l : ∀ q, TangentSpace I (b q)} (F : AncientFlow I M)
    (hτ : Continuous τ) (hb : Continuous b) (ht : ∀ q, τ q ≤ 0)
    (hw : Slot I z b w) (hl : Slot I z b l) :
    ContinuousAt (fun q => ricciTensor (F.S.metric (τ q)) (b q) (w q) (l q)) z := by
  apply slot_two hw hl (fun q => ricBilin (F.S.metric (τ q)) (b q))
  intro U V
  have hc := tensor_cont F.onPast.ricciCont hτ hb ht (z := z) ![U,V]
  have he (x : M) : (fun i => ![U,V] i x) = vec2 (I := I) (U x) (V x) := by
    funext i; fin_cases i <;> rfl
  simp only [he,SolutionFamily.ricci,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor] at hc
  exact hc

def ricValues (g : SmoothRiemannianMetric I M) (x : M) : Set ℝ :=
  {c | ∃ u, g.inner x u u = 1 ∧ ricciTensor g x u u = c}

def ricQuot (g : SmoothRiemannianMetric I M) (x : M)
    (u : TangentSpace I x) : ℝ := ricciTensor g x u u / g.inner x u u

omit [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M] in
theorem ric_param (g : SmoothRiemannianMetric I M) (x : M)
    {L : E →ₗ[ℝ] TangentSpace I x} (hL : Function.Bijective L) :
    ricValues g x = (fun z : E => ricQuot g x (L z)) '' Metric.sphere 0 1 := by
  ext c
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨z,rfl⟩ := hL.2 u
    have hn : z ≠ 0 := by rintro rfl; simp at h
    have hr := norm_pos_iff.mpr hn
    refine ⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hn),?_⟩
    simp only [ricQuot,map_smul,smul_apply,smul_eq_mul,h]
    field_simp
  rintro ⟨z,hz,rfl⟩
  have hn : L z ≠ 0 := by
    intro he
    have hz₀ := hL.1 (he.trans (map_zero L).symm)
    simp [hz₀] at hz
  obtain ⟨a,_,ha⟩ := unit_scale hn g
  refine ⟨a • L z,ha,?_⟩
  simp only [map_smul,smul_apply,smul_eq_mul] at ha
  simp only [ricQuot,map_smul,smul_apply,smul_eq_mul]
  rw [eq_div_iff (g.pos x _ hn).ne']
  calc
    _ = (a*(a*g.inner x (L z) (L z))) * ricciTensor g x (L z) (L z) := by ring
    _ = _ := by rw [ha,one_mul]

theorem ric_range [CompactSpace M] (F : AncientFlow I M) {t : ℝ} (ht : t ≤ 0) :
    IsCompact (⋃ x, ricValues (F.S.metric t) x) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  refine compact_range (isCompact_sphere (0 : E) 1)
    (fun x => ricValues (F.S.metric t) x) ?_
  intro p
  obtain ⟨V,hV⟩ := basis_near (F.S.metric t) p
  let d := fun r : M × E => r.1
  let Z := fun r : M × E => basisMap V (d r) r.2
  refine ⟨fun r => ricQuot (F.S.metric t) (d r) (Z r),?_⟩
  filter_upwards [hV] with q hq
  refine ⟨ric_param (F.S.metric t) q (L := basisMap V q) hq,?_⟩
  intro z hz
  have hZ : Slot I (q,z) d Z := basis_slot V d continuous_snd.continuousAt
  have hn : Z (q,z) ≠ 0 := by
    intro he
    have hz₀ : z = 0 := hq.1 (he.trans (map_zero _).symm)
    simp [hz₀] at hz
  have hc := ip_cont F (τ := fun _ => t) continuous_const continuous_fst (fun _ => ht) hZ hZ
  exact (ric_cont F (τ := fun _ => t) continuous_const continuous_fst
    (fun _ => ht) hZ hZ).div hc ((F.S.metric t).pos _ _ hn).ne'

theorem ric_max [CompactSpace M] [Nonempty M] (hk : F.Kahler J)
    {t : ℝ} (ht : t ≤ 0) (hd : Module.finrank ℝ E = 4) :
    let g := F.S.metric t
    ∃ p : M, ∃ a, g.inner p a a = 1 ∧
      ∀ y : M, ∀ z, g.inner y z z = 1 →
        ricciTensor g y z z ≤ ricciTensor g p a a := by
  let g := F.S.metric t
  let p : M := Classical.arbitrary M
  obtain ⟨e,he⟩ := exists_adapted (hk t ht) hd p
  have hm : ricciTensor g p (e 0) (e 0) ∈ ⋃ x, ricValues g x :=
    mem_iUnion.mpr ⟨p,e 0,by simpa using he.orth 0 0,rfl⟩
  obtain ⟨c,hc,hm'⟩ := (ric_range F ht).exists_isMaxOn ⟨_,hm⟩ continuousOn_id
  obtain ⟨q,a,ha,rfl⟩ := mem_iUnion.mp hc
  exact ⟨q,a,ha,fun y z hz => hm' (mem_iUnion.mpr ⟨y,z,hz,rfl⟩)⟩

end TwoPlanes
end AncientKRF
end
