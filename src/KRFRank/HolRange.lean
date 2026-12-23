import KRFRank.HolPolar
import KRFRank.PairBasis
import KRFRank.PairRange

/-! # A maximal holomorphic section on a compact slice -/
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



def holValues (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) : Set ℝ :=
  {c | ∃ u, g.inner x u u = 1 ∧ bisec (paperRm g x) (J x) u u = c}

def holQuot (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M)
    (u : TangentSpace I x) : ℝ := bisec (paperRm g x) (J x) u u / g.inner x u u ^ 2

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem hol_param (hk : IsKahler g J) (x : M)
    {L : E →ₗ[ℝ] TangentSpace I x} (hL : Function.Bijective L) :
    holValues g J x = (fun z : E => holQuot g J x (L z)) '' Metric.sphere 0 1 := by
  have hs := (hk.identities x).hol_scale (paperRm_smul g x)
  ext c
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨z,rfl⟩ := hL.2 u
    have hn : z ≠ 0 := by rintro rfl; simp at h
    have hr := norm_pos_iff.mpr hn
    refine ⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hn),?_⟩
    simp only [holQuot,map_smul,hs,smul_apply,smul_eq_mul,h]
    field_simp
  rintro ⟨z,hz,rfl⟩
  have hn : L z ≠ 0 := by
    intro he
    have hz₀ := hL.1 (he.trans (map_zero L).symm)
    simp [hz₀] at hz
  obtain ⟨a,_,ha⟩ := unit_scale hn g
  refine ⟨a • L z,ha,?_⟩
  simp only [map_smul,smul_apply,smul_eq_mul] at ha
  simp only [holQuot,hs]
  rw [eq_div_iff (pow_ne_zero 2 (g.pos x _ hn).ne')]
  calc
    _ = (a*(a*g.inner x (L z) (L z)))^2 * bisec (paperRm g x) (J x) (L z) (L z) := by ring
    _ = _ := by rw [ha,one_pow,one_mul]

omit [BoundarylessManifold I M] in
theorem hol_range [CompactSpace M] (hk : F.Kahler J) {t : ℝ} (ht : t ≤ 0) :
    IsCompact (⋃ x, holValues (F.S.metric t) J x) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  refine compact_range (isCompact_sphere (0 : E) 1)
    (fun x => holValues (F.S.metric t) J x) ?_
  intro p
  obtain ⟨V,hV⟩ := basis_near (F.S.metric t) p
  let d := fun r : M × E => r.1
  let Z := fun r : M × E => basisMap V (d r) r.2
  refine ⟨fun r => holQuot (F.S.metric t) J (d r) (Z r),?_⟩
  filter_upwards [hV] with q hq
  refine ⟨hol_param (hk t ht) q (L := basisMap V q) hq,?_⟩
  intro z hz
  have hZ : Slot I (q,z) d Z := basis_slot V d continuous_snd.continuousAt
  have hn : Z (q,z) ≠ 0 := by
    intro he
    have hz₀ : z = 0 := hq.1 (he.trans (map_zero _).symm)
    simp [hz₀] at hz
  have hc := ip_cont F (τ := fun _ => t) continuous_const continuous_fst (fun _ => ht) hZ hZ
  exact (bisec_cont F hk (τ := fun _ => t) continuous_const continuous_fst
    (fun _ => ht) hZ hZ).div (hc.pow 2) (pow_ne_zero 2 ((F.S.metric t).pos _ _ hn).ne')

omit [BoundarylessManifold I M] in
theorem hol_max [CompactSpace M] [Nonempty M] (hk : F.Kahler J)
    {t : ℝ} (ht : t ≤ 0) (hd : Module.finrank ℝ E = 4) :
    let g := F.S.metric t
    ∃ p : M, ∃ a, g.inner p a a = 1 ∧
      ∀ y : M, ∀ z, g.inner y z z = 1 →
        bisec (paperRm g y) (J y) z z ≤ bisec (paperRm g p) (J p) a a := by
  let g := F.S.metric t
  let p : M := Classical.arbitrary M
  obtain ⟨e,he⟩ := exists_adapted (hk t ht) hd p
  have hm : bisec (paperRm g p) (J p) (e 0) (e 0) ∈ ⋃ x, holValues g J x :=
    mem_iUnion.mpr ⟨p,e 0,by simpa using he.orth 0 0,rfl⟩
  obtain ⟨c,hc,hm'⟩ := (hol_range hk ht).exists_isMaxOn ⟨_,hm⟩ continuousOn_id
  obtain ⟨q,a,ha,rfl⟩ := mem_iUnion.mp hc
  exact ⟨q,a,ha,fun y z hz => hm' (mem_iUnion.mpr ⟨y,z,hz,rfl⟩)⟩

end TwoPlanes
end AncientKRF
end
