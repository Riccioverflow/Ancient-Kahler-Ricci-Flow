import KRFRank.HolTraceGeneral
import KRFRank.EinsteinScale
import KRFRank.HolRange

/-! # Rigidity at the trace bound on holomorphic sectional curvature -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

theorem Einstein.hol_upper_rigid (he : Einstein g l) (hk : IsKahler g J)
    (hcl : c * ((Rk:ℝ)+2) ≤ 4*l)
    (hm : ∀ y : M, ∀ z, g.inner y z z = 1 → bisec (paperRm g y) (J y) z z ≤ c) :
    ConstantHol g J c := by
  intro x u hu
  obtain ⟨f,i,hf,hi⟩ := through_unit hu
  have k := (space_identities hk c x).subtract_tensor (hk.identities x)
  have h := k.hol_zero_of_trace f (by
    intro z
    change 0 ≤ bisec (complexSpaceTensor g J c x) (J x) z z - bisec (paperRm g x) (J x) z z
    rw [space_hol hk]
    exact sub_nonneg.mpr (hol_homogeneous hk (hm x) z)) (by
    intro j
    change ∑ a, (bisec (complexSpaceTensor g J c x) (J x) (f j) (f a) -
      bisec (paperRm g x) (J x) (f j) (f a)) ≤ 0
    rw [Finset.sum_sub_distrib,space_trace hk c hf,bisectional_trace hk hf,he x,hf,ite_eq_left rfl]
    linarith only [hcl]) i
  change bisec (complexSpaceTensor g J c x) (J x) (f i) (f i) -
    bisec (paperRm g x) (J x) (f i) (f i) = 0 at h
  rw [hi,space_hol hk,hu,one_pow,mul_one] at h
  exact (sub_eq_zero.mp h).symm

variable [SigmaCompactSpace M] {F : AncientFlow I M}

omit [BoundarylessManifold I M] in
theorem hol_max_general [NeZero Rk] [CompactSpace M] [Nonempty M] (hk : F.Kahler J)
    {t : ℝ} (ht : t ≤ 0) :
    let g := F.S.metric t
    ∃ p : M, ∃ a, g.inner p a a = 1 ∧
      ∀ y : M, ∀ z, g.inner y z z = 1 →
        bisec (paperRm g y) (J y) z z ≤ bisec (paperRm g p) (J p) a a := by
  let g := F.S.metric t
  let p : M := Classical.arbitrary M
  let : NeZero (Module.finrank ℝ (TangentSpace I p)) := ⟨NeZero.ne Rk⟩
  obtain ⟨e,he⟩ := exists_orthonormal_basis g p
  have hm : bisec (paperRm g p) (J p) (e 0) (e 0) ∈ ⋃ x, holValues g J x :=
    mem_iUnion.mpr ⟨p,e 0,by simpa using he 0 0,rfl⟩
  obtain ⟨c,hc,hm'⟩ := (hol_range hk ht).exists_isMaxOn ⟨_,hm⟩ continuousOn_id
  obtain ⟨q,a,ha,rfl⟩ := mem_iUnion.mp hc
  exact ⟨q,a,ha,fun y z hz => hm' (mem_iUnion.mpr ⟨y,z,hz,rfl⟩)⟩


end AncientKRF.TwoPlanes
end
