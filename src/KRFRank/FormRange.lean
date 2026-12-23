import KRFRank.HolRange
import KRFRank.PairBasis
import KRFRank.PairRange

/-! # The maximum of a smooth two-tensor on a compact slice -/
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




open TensorNabla.Regularity

def formAt (B : TF 2) (x : M) : Form (TangentSpace I x) := by
  have h₀ (a b c : TangentSpace I x) :
      Function.update (vec2 (I := I) a b) 0 c = vec2 (I := I) c b := by
    funext i; fin_cases i <;> rfl
  have h₁ (a b c : TangentSpace I x) :
      Function.update (vec2 (I := I) a b) 1 c = vec2 (I := I) a c := by
    funext i; fin_cases i <;> rfl
  refine LinearMap.mk₂ ℝ (fun v w => B x (vec2 v w)) ?_ ?_ ?_ ?_
  · intro a b c
    simpa only [h₀] using (B x).map_update_add (vec2 a c) 0 a b
  · intro a b c
    simpa only [h₀,smul_eq_mul] using (B x).map_update_smul (vec2 b c) 0 a b
  · intro a b c
    simpa only [h₁] using (B x).map_update_add (vec2 a b) 1 b c
  intro a b c
  simpa only [h₁,smul_eq_mul] using (B x).map_update_smul (vec2 b c) 1 a c

variable (B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2)

omit [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem formAt_apply (x : M) (a b : TangentSpace I x) :
    formAt B x a b = B x (vec2 a b) := rfl

omit [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem form_cont {P : Type*} [TopologicalSpace P] {z : P} {b : P → M}
    {w l : ∀ q, TangentSpace I (b q)} (hb : Continuous b)
    (hw : Slot I z b w) (hl : Slot I z b l) :
    ContinuousAt (fun q => formAt B (b q) (w q) (l q)) z := by
  apply slot_two hw hl (fun q => formAt B (b q))
  intro U V
  have hc : ContMDiff I 𝓘(ℝ,ℝ) ∞ (fun x => B x (fun i => ![U,V] i x)) :=
    tensor0SField_eval_smooth_slots_contMDiffAt B ![U,V]
  have he (x : M) : (fun i => ![U,V] i x) = vec2 (I := I) (U x) (V x) := by
    funext i; fin_cases i <;> rfl
  simp only [he] at hc
  exact (hc.continuous.comp hb).continuousAt

def formValues (g : SmoothRiemannianMetric I M) (x : M) : Set ℝ :=
  {c | ∃ u, g.inner x u u = 1 ∧ formAt B x u u = c}

def formQuot (g : SmoothRiemannianMetric I M) (x : M)
    (u : TangentSpace I x) : ℝ := formAt B x u u / g.inner x u u

omit [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M] [BoundarylessManifold I M] [T2Space M] in
theorem form_param (g : SmoothRiemannianMetric I M) (x : M)
    {L : E →ₗ[ℝ] TangentSpace I x} (hL : Function.Bijective L) :
    formValues B g x = (fun z : E => formQuot B g x (L z)) '' Metric.sphere 0 1 := by
  ext c
  constructor
  · rintro ⟨u,h,rfl⟩
    obtain ⟨z,rfl⟩ := hL.2 u
    have hn : z ≠ 0 := by rintro rfl; simp at h
    have hr := norm_pos_iff.mpr hn
    refine ⟨‖z‖⁻¹ • z,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hn),?_⟩
    simp only [formQuot,map_smul,smul_apply,LinearMap.smul_apply,smul_eq_mul,h]
    field_simp
  rintro ⟨z,hz,rfl⟩
  have hn : L z ≠ 0 := by
    intro he
    have hz₀ := hL.1 (he.trans (map_zero L).symm)
    simp [hz₀] at hz
  obtain ⟨a,_,ha⟩ := unit_scale hn g
  refine ⟨a • L z,ha,?_⟩
  simp only [map_smul,smul_apply,smul_eq_mul] at ha
  simp only [formQuot,map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [eq_div_iff (g.pos x _ hn).ne']
  calc
    _ = (a*(a*g.inner x (L z) (L z))) * formAt B x (L z) (L z) := by ring
    _ = _ := by rw [ha,one_mul]

omit [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem form_range [CompactSpace M] (g : SmoothRiemannianMetric I M) :
    IsCompact (⋃ x, formValues B g x) := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  refine compact_range (isCompact_sphere (0 : E) 1)
    (fun x => formValues B g x) ?_
  intro p
  obtain ⟨V,hV⟩ := basis_near g p
  let d := fun r : M × E => r.1
  let Z := fun r : M × E => basisMap V (d r) r.2
  refine ⟨fun r => formQuot B g (d r) (Z r),?_⟩
  filter_upwards [hV] with q hq
  refine ⟨form_param B g q (L := basisMap V q) hq,?_⟩
  intro z hz
  have hZ : Slot I (q,z) d Z := basis_slot V d continuous_snd.continuousAt
  have hn : Z (q,z) ≠ 0 := by
    intro he
    have hz₀ : z = 0 := hq.1 (he.trans (map_zero _).symm)
    simp [hz₀] at hz
  have hc : ContinuousAt (fun r => g.inner (d r) (Z r) (Z r)) (q,z) := by
    have hh := form_cont (MetricCompatibility.Tensor.metricTensorField g) continuous_fst hZ hZ
    simp only [formAt_apply,MetricCompatibility.Tensor.metricTensorField_apply] at hh
    exact hh
  exact (form_cont B continuous_fst hZ hZ).div hc (g.pos _ _ hn).ne'

omit [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem form_max [CompactSpace M] [Nonempty M] (hk : IsKahler g J)
    (hd : Module.finrank ℝ E = 4) :
    ∃ p : M, ∃ a, g.inner p a a = 1 ∧
      ∀ y : M, ∀ z, g.inner y z z = 1 →
        formAt B y z z ≤ formAt B p a a := by
  let p : M := Classical.arbitrary M
  obtain ⟨e,he⟩ := exists_adapted hk hd p
  have hm : formAt B p (e 0) (e 0) ∈ ⋃ x, formValues B g x :=
    mem_iUnion.mpr ⟨p,e 0,by simpa using he.orth 0 0,rfl⟩
  obtain ⟨c,hc,hm'⟩ := (form_range B g).exists_isMaxOn ⟨_,hm⟩ continuousOn_id
  obtain ⟨q,a,ha,rfl⟩ := mem_iUnion.mp hc
  exact ⟨q,a,ha,fun y z hz => hm' (mem_iUnion.mpr ⟨y,z,hz,rfl⟩)⟩

end TwoPlanes
end AncientKRF
end
