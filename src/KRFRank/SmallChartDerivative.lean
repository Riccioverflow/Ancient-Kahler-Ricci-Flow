import KRFRank.ChartFunctional

/-! # A vanishing horizontal differential gives small chart derivatives uniformly in the fiber -/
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

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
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

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


omit [BoundarylessManifold I M] [I.Boundaryless] [CompleteSpace E]

theorem HorizontalSet.small_derivatives (h : HorizontalSet g S)
    (hB : ∀ u v : TangentSpace I x, metricNabla0S g B x (vec3 v u u) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ u : TangentSpace I y, (⟨y,u⟩ : TM) ∈ S →
      ∀ w : E, |chartFunctional g B x ⟨y,u⟩ w| ≤ ε * ‖w‖ := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨D,hD,he⟩ := chartFunctional_extension g B x
  let A := (S ×ˢ Metric.sphere (0 : E) 1) ∩ {q : TM × E | ε ≤ |D q|}
  let pr := fun q : TM × E => q.1.proj
  have hc : IsCompact A := (h.compact.prod (isCompact_sphere (0 : E) 1)).inter_right
    (isClosed_le continuous_const hD.abs)
  have hp : Continuous pr := (FiberBundle.continuous_proj E (TangentSpace I)).comp continuous_fst
  have hn : x ∈ (pr '' A)ᶜ := by
    rintro ⟨⟨⟨y,u⟩,v⟩,hv,hx⟩
    change y = x at hx
    subst y
    have hh : ε ≤ |D (⟨x,u⟩,v)| := hv.2
    rw [he.self_of_nhds] at hh
    change ε ≤ |metricNabla0S g B x (vec3 (tangentConstInChart (I := I) x v x) u u)| at hh
    rw [hB,abs_zero] at hh
    exact hε.not_ge hh
  filter_upwards [(hc.image hp).isClosed.isOpen_compl.mem_nhds hn,he] with y hy hE
  intro u hu v
  by_cases hv : v = 0
  · simp [hv]
  let w := ‖v‖⁻¹ • v
  have hh : |D (⟨y,u⟩,w)| < ε := by
    by_contra! hh
    exact hy ⟨(⟨y,u⟩,w),⟨⟨hu,mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩,hh⟩,rfl⟩
  rw [hE] at hh
  dsimp only [w] at hh
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (by positivity : 0 < ‖v‖⁻¹),
    inv_mul_lt_iff₀ (norm_pos_iff.mpr hv),mul_comm] at hh
  exact hh.le


end AncientKRF.TwoPlanes
end
