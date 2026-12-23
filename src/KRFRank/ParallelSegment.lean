import KRFRank.FixedParallel
import KRFRank.PairSecond

/-! # Parallel complex lines on a geodesic segment fixed by an isometry -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
variable {U V : ∀ s, TangentSpace I (γ s)} {t : ℝ} {A : M ≃ₘ⟮I,I⟯ M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
variable {b : ℝ}

abbrev velocity (γ : ℝ → M) (s : ℝ) : TangentSpace I (γ s) := mfderiv Iᵣ I γ s (1:ℝ)

def ParallelSegment (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (U : ∀ s, TangentSpace I (γ s)) (b : ℝ) : Prop :=
  ∀ t ∈ Icc 0 b, Stationary g γ U t

omit [I.Boundaryless] [T2Space M] in
theorem velocity_stationary (hc : ContMDiff Iᵣ I ∞ γ) (hg : IsGeodesic g γ) (t : ℝ) :
    Stationary g γ (velocity (I := I) γ) t := by
  have hv : Coordinates.IsSmoothVariation (I := I) (fun _ => γ) :=
    ((hc.of_le (by decide : ((8:ℕ) : WithTop ℕ∞) ≤ ∞)).comp contMDiff_snd)
  exact ⟨FirstVariation.velocityField_chartRep_differentiableAt (I := I) (fun _ => γ) hv t,
    covDerivAlong_velocity_eq_zero_of_hasGeodesicEquationAt_of_contMDiffAt_two g γ t
      (hc.contMDiffAt.of_le (by decide)) (hg t)⟩

theorem segment_line (hk : IsKahler g J) (hc : ContMDiff Iᵣ I ∞ γ)
    (hb : 0 < b) (u : TangentSpace I (γ 0)) :
    ∃ U : ∀ s, TangentSpace I (γ s), U 0 = u ∧ ParallelSegment g γ U b ∧
      ParallelSegment g γ (fun s => J (γ s) (U s)) b := by
  obtain ⟨δ,hδ,U,hu,hd,hp,hs⟩ :=
    Construction.parallelTransport_section_contMDiffOn_Ioo g γ hc hb u
  have hsub : Icc (0:ℝ) b ⊆ Ioo (-δ) (b+δ) := fun s h =>
    ⟨by linarith only [hδ,h.1],by linarith only [hδ,h.2]⟩
  refine ⟨U,hu,fun s h => ⟨hd s (hsub h),hp s (hsub h)⟩,fun s h => ?_⟩
  obtain ⟨hJ,hJ'⟩ := Cover.rotate_along hk U s (hs.contMDiffAt (isOpen_Ioo.mem_nhds (hsub h)))
  constructor
  · exact ((contMDiffAt_tangentField_iff (V := fun s => J (γ s) (U s))).mp hJ).2.differentiableAt
      (by simp)
  exact hJ'.trans (by rw [hp s (hsub h),map_zero])

omit [T2Space M] in
theorem ParallelSegment.inner (hu : ParallelSegment g γ U b) (hv : ParallelSegment g γ V b)
    (hc : ContMDiff Iᵣ I ∞ γ) (ht : t ∈ Icc 0 b) :
    g.inner (γ t) (U t) (V t) = g.inner (γ 0) (U 0) (V 0) :=
  Construction.parallel_transport_preserves_inner_product g γ (N := 2) le_rfl
    (hc.of_le (by decide)) (lo := 0) (hi := b) U V (fun s h => (hu s h).1)
    (fun s h => (hv s h).1) (fun s h => (hu s h).2) (fun s h => (hv s h).2) t ht

theorem ParallelSegment.turn {c s : ℝ} (hu : ParallelSegment g γ U b)
    (hv : ParallelSegment g γ V b) (hc : ContMDiff Iᵣ I ∞ γ)
    (ha : ∀ x v w, g.inner (A x) (mfderiv I I A x v) (mfderiv I I A x w) = g.inner x v w)
    (hh : ∀ s, A (γ s) = γ s)
    (he : (mfderiv I I A (γ 0) (U 0) : E) = c • (U 0 : E) + s • (V 0 : E))
    (ht : t ∈ Icc 0 b) :
    (mfderiv I I A (γ t) (U t) : E) = c • (U t : E) + s • (V t : E) := by
  let X (r : ℝ) : TangentSpace I (γ r) := (mfderiv I I A (γ r) (U r) : E)
  let Y (r : ℝ) : TangentSpace I (γ r) := c • U r + s • V r
  have hX : ParallelSegment g γ X b := fun r h =>
    fixed_parallel (hu r h) ha hh (hc.mdifferentiable (by simp) r)
  have hY : ParallelSegment g γ Y b := fun r h =>
    parallel_add (parallel_mul c (hu r h)) (parallel_mul s (hv r h))
  exact Construction.parallel_transport_unique_of_eq_at_point g γ (N := 2) le_rfl
    (hc.of_le (by decide)) (lo := 0) (hi := b) X Y (fun r h => (hX r h).1)
    (fun r h => (hY r h).1) (fun r h => (hX r h).2) (fun r h => (hY r h).2)
    (left_mem_Icc.mpr (ht.1.trans ht.2)) he t ht

end AncientKRF.Soliton
end
