import KRFRank.SectionValue
import KRFRank.PairRange

/-! # Attainment for the shifted sectional test -/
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

set_option maxHeartbeats 980000

set_option backward.isDefEq.respectTransparency false

open Metric

def sectionValues (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) (d : ℝ) : Set ℝ :=
  {c | ∃ u v, weight g x u v = 1 ∧ testValue g J x u v + d = c}

def normalizedValue (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M)
    (u v : TangentSpace I x) : ℝ := testValue g J x u v / weight g x u v ^ 2

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem normalized_mem (J : TangentJ I M) (h : 0 < weight g x u v) (d : ℝ) :
    normalizedValue g J x u v + d ∈ sectionValues g J x d := by
  let r := (Real.sqrt (weight g x u v))⁻¹
  have hr : r^2 = (weight g x u v)⁻¹ := by unfold r; rw [inv_pow,Real.sq_sqrt h.le]
  refine ⟨r • u,r • v,?_,?_⟩
  · rw [weight_scale,hr,inv_mul_cancel₀ h.ne']
  rw [value_scale,show r^4 = (r^2)^2 by ring,hr,inv_pow,normalizedValue,div_eq_mul_inv,mul_comm]

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem sectionValues_param (g : SmoothRiemannianMetric I M) (J : TangentJ I M) (x : M) (d : ℝ)
    {L : E →ₗ[ℝ] TangentSpace I x} (hL : Function.Bijective L) :
    sectionValues g J x d = (fun z : E × E => normalizedValue g J x (L z.1) (L z.2) + d) '' sphere 0 1 := by
  ext c
  constructor
  · rintro ⟨u,v,h,rfl⟩
    obtain ⟨a,rfl⟩ := hL.2 u
    obtain ⟨b,rfl⟩ := hL.2 v
    have hn : (a,b) ≠ (0 : E × E) := by
      intro hz
      have ha : a = 0 := congrArg Prod.fst hz
      have hb : b = 0 := congrArg Prod.snd hz
      simp [ha,hb,weight] at h
    let r := ‖(a,b)‖⁻¹
    have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hn)
    refine ⟨r • (a,b),mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hn),?_⟩
    change normalizedValue g J x (L (r • a)) (L (r • b)) + d = _
    rw [map_smul,map_smul,normalizedValue,value_scale,weight_scale,h]
    congr 1
    field_simp
  rintro ⟨z,hz,rfl⟩
  exact normalized_mem J (weight_frame_pos g x hL.1 hz) d


variable [SigmaCompactSpace M] {F : AncientFlow I M}

omit [BoundarylessManifold I M] in
theorem normalizedValue_cont {P : Type*} [TopologicalSpace P] {τ : P → ℝ} {b : P → M} {p : P}
    {Z W : ∀ q, TangentSpace I (b q)} (hk : F.Kahler J)
    (ha : Continuous τ) (hd : Continuous b) (ht : ∀ q, τ q ≤ 0)
    (hZ : Slot I p b Z) (hW : Slot I p b W)
    (hn : 0 < weight (F.S.metric (τ p)) (b p) (Z p) (W p)) :
    ContinuousAt (fun q => normalizedValue (F.S.metric (τ q)) J (b q) (Z q) (W q)) p := by
  have hc := (ip_cont F ha hd ht hZ hZ).add (ip_cont F ha hd ht hW hW)
  have hi := ((ip_cont F ha hd ht hZ hW).pow 2).add
    ((ip_cont F ha hd ht hZ (hW.rotate (hk 0 le_rfl))).pow 2)
  exact ((onPair_cont F hk ha hd ht hZ hW).add ((hc.pow 2).sub
    (continuousAt_const.mul hi))).div (hc.pow 2) (pow_ne_zero _ hn.ne')

omit [BoundarylessManifold I M] in
theorem section_range {P : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    {τ : P → ℝ} {b : P → M} (hk : F.Kahler J)
    {f : P → ℝ} (hf : Continuous f) (hτ : Continuous τ) (hb : Continuous b) (ht : ∀ q, τ q ≤ 0) :
    IsCompact (⋃ q, sectionValues (F.S.metric (τ q)) J (b q) (f q)) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  refine compact_range (isCompact_sphere (0 : E × E) 1)
    (fun q => sectionValues (F.S.metric (τ q)) J (b q) (f q)) ?_
  intro p
  obtain ⟨V,hV⟩ := basis_near (F.S.metric 0) (b p)
  let X := P × E × E
  let a := fun r : X => τ r.1
  let d := fun r : X => b r.1
  let Z := fun r : X => basisMap V (d r) r.2.1
  let W := fun r : X => basisMap V (d r) r.2.2
  refine ⟨fun r => normalizedValue (F.S.metric (a r)) J (d r) (Z r) (W r) + f r.1,?_⟩
  filter_upwards [(hb.continuousAt (x := p)).eventually hV] with q hq
  refine ⟨sectionValues_param (F.S.metric (τ q)) J (b q) (f q) (L := basisMap V (b q)) hq,?_⟩
  intro z hz
  have hZ : Slot I (q,z) d Z := basis_slot V d (continuous_fst.comp continuous_snd).continuousAt
  have hW : Slot I (q,z) d W := basis_slot V d (continuous_snd.comp continuous_snd).continuousAt
  have ha : Continuous a := hτ.comp continuous_fst
  have hd : Continuous d := hb.comp continuous_fst
  have hn : 0 < weight (F.S.metric (τ q)) (b q) (Z (q,z)) (W (q,z)) :=
    weight_frame_pos (F.S.metric (τ q)) (b q) (L := basisMap V (b q)) hq.1 hz
  exact (normalizedValue_cont hk ha hd (fun r => ht r.1) hZ hW hn).add
    (hf.comp continuous_fst).continuousAt

end TwoPlanes
end AncientKRF
end
