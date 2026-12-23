import KRFRank.MaximumProjection
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction.LinearEquiv

/-! # The projection onto the maximizing span commutes with parallel transport -/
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


variable {y : M} {b t : ℝ} {γ : ℝ → M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction

omit [I.Boundaryless] [T2Space M] [BoundarylessManifold I M] in
theorem maxProjection_equivariant (A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y)
    (ha : ∀ v w, g.inner y (A v) (A w) = g.inner x v w)
    (he : ∀ v, MaxLine g J (A v) c ↔ MaxLine g J v c) (v : TangentSpace I x) :
    maxProjection g J c y (A v) = A (maxProjection g J c x v) := by
  have hm : Submodule.map A.toLinearMap (maxSpan g J c x) = maxSpan g J c y := by
    unfold maxSpan
    rw [Submodule.map_span]
    congr 1
    ext w
    obtain ⟨u,rfl⟩ := A.surjective w
    constructor
    · rintro ⟨z,hz,h⟩
      have hu : z = u := A.injective h
      subst z
      exact (he u).mpr hz
    exact fun h => ⟨u,(he u).mp h,rfl⟩
  obtain ⟨h₀,h₁⟩ := maxProjection_spec g J c x v
  apply maxProjection_unique
  · rw [← hm]
    exact ⟨_,h₀,rfl⟩
  rw [← hm]
  rintro _ ⟨w,hw,rfl⟩
  change g.inner y _ (A w) = g.inner y _ (A w)
  rw [ha,ha,h₁ _ hw]

variable [CompactSpace M] [ConnectedSpace M]

theorem MaxFamily.equiv_line (h : MaxFamily g J c)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b) (v : TangentSpace I (γ 0)) :
    MaxLine g J (parallelTransportLinearEquivOnIcc g γ (hγ.of_le (by decide)) hb v) c ↔
      MaxLine g J v c := by
  let h₂ : ContMDiff Iᵣ I (2 : ℕ∞) γ := hγ.of_le (by decide)
  let U := parallelTransportSectionOnIcc g γ h₂ hb v
  have hU (t) (ht : t ∈ Icc 0 b) : Stationary g γ U t :=
    ⟨parallelTransportSectionOnIcc_differentiableAt g γ h₂ hb v ht,
     parallelTransportSectionOnIcc_covDerivAlong g γ h₂ hb v ht⟩
  have ht := h.horizontal.transport_iff h.kahler hγ hb hU b ⟨hb.le,le_rfl⟩
  rw [show U 0 = v from parallelTransportSectionOnIcc_initial g γ h₂ hb v] at ht
  exact ⟨fun hu => h.line (ht.mp ⟨hu.unit,hu.value⟩),
    fun hu => h.line (ht.mpr ⟨hu.unit,hu.value⟩)⟩

theorem MaxFamily.projection_along (h : MaxFamily g J c)
    (hγ : ContMDiff Iᵣ I ∞ γ) (hb : 0 < b) {U V : ∀ t, TangentSpace I (γ t)}
    (hU : ∀ t ∈ Icc 0 b, Stationary g γ U t) (hV : ∀ t ∈ Icc 0 b, Stationary g γ V t) :
    g.inner (γ b) (maxProjection g J c (γ b) (U b)) (V b) =
      g.inner (γ 0) (maxProjection g J c (γ 0) (U 0)) (V 0) := by
  let h₂ : ContMDiff Iᵣ I (2 : ℕ∞) γ := hγ.of_le (by decide)
  let A := parallelTransportLinearEquivOnIcc g γ h₂ hb
  have ha := parallelTransportLinearEquivOnIcc_inner g γ h₂ hb
  have hh (W : ∀ t, TangentSpace I (γ t)) (hw : ∀ t ∈ Icc 0 b, Stationary g γ W t) :
      W b = A (W 0) := by
    let Z := parallelTransportSectionOnIcc g γ h₂ hb (W 0)
    exact parallel_transport_unique_of_eq_at_point g γ (N := 2) le_rfl h₂
      W Z (fun t ht => (hw t ht).1)
      (fun _ ht => parallelTransportSectionOnIcc_differentiableAt g γ h₂ hb _ ht)
      (fun t ht => (hw t ht).2)
      (fun _ ht => parallelTransportSectionOnIcc_covDerivAlong g γ h₂ hb _ ht)
      (left_mem_Icc.mpr hb.le) (parallelTransportSectionOnIcc_initial g γ h₂ hb _).symm
      b ⟨hb.le,le_rfl⟩
  rw [hh U hU,hh V hV,maxProjection_equivariant A ha (h.equiv_line hγ hb)]
  exact ha _ _

end AncientKRF.TwoPlanes
end
