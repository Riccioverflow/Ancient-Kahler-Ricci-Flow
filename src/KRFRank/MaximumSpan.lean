import KRFRank.MaximumProjection

/-! # Scalar projection implies parallel curvature -/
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


local notation "K" => riemannOp (metricCov g) x
local notation "T" => paperRm g x
local notation "j" => J x
local notation "D" => dRm g x
variable {a b p q z w : TangentSpace I x}

variable [CompactSpace M] [ConnectedSpace M]
variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

namespace MaxFamily
variable (h : MaxFamily g J c)
include h

theorem derivative_on_span (hu : u ∈ maxSpan g J c x) (p v z w : TangentSpace I x) :
    D p u v z w = 0 := by
  let L : TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun y => D p y v z w
      map_add' := fun _ _ => dRm_add g x p _ _ _ _ _
      map_smul' := fun _ _ => dRm_smul g x p _ _ _ _ _ }
  have hle : maxSpan g J c x ≤ LinearMap.ker L :=
    Submodule.span_le.mpr fun _ ha => LinearMap.mem_ker.mpr (h.one_derivative ha _ _ _ _)
  exact LinearMap.mem_ker.mp (hle hu)

theorem parallel_of_span (hs : maxSpan g J c x = ⊤) :
    metricNabla0S g (metricRm04 g) x = 0 := by
  ext z
  have hz : z = vec5 (I := I) (z 0) (z 1) (z 2) (z 3) (z 4) := by
    funext i; fin_cases i <;> rfl
  change metricNabla0S g (metricRm04 g) x z = 0
  rw [hz,← dRm_eq_vec]
  exact h.derivative_on_span (by rw [hs]; trivial) _ _ _ _

omit [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)] in
theorem span_of_scalar {d : ℝ}
    (hd : ∀ a b, g.inner x (maxProjection g J c x a) b = d * g.inner x a b) :
    maxSpan g J c x = ⊤ := by
  obtain ⟨u,hu⟩ := h.exists_line x
  have he := hd u u
  rw [maxProjection_self hu,hu.unit,mul_one] at he
  apply top_unique
  intro w _
  have hh : maxProjection g J c x w = w := by
    apply inner_ext g
    intro a
    rw [g.symm,hd,← he,one_mul,g.symm]
  exact hh ▸ (maxProjection_spec g J c x w).1

end MaxFamily

end AncientKRF.TwoPlanes
end
