import FullKRF.PointedBalls

/-! # The regions obtained by pulling back subsets of a pointed comparison chart -/
noncomputable section
open Bundle Manifold Set TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric.TensorInner

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1450000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ D H'}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric I' N}
  {J : TangentJ I M} {J' : TangentJ I' N} {x : M} {y : N} {ε : ℝ}



namespace PointedComparison
omit [FiniteDimensional ℝ E] [T2Space M] [FiniteDimensional ℝ D] [T2Space N]
variable (C : PointedComparison g x h y ε) {S T : Set N} {p : M}

def region (S : Set N) : Set M :=
  {p | ∃ hp : p ∈ C.U, (C.φ ⟨p,hp⟩).val ∈ S}

theorem region_mono (hst : S ⊆ T) : C.region S ⊆ C.region T := by
  rintro p ⟨hp,h⟩
  exact ⟨hp,hst h⟩

theorem region_open (hs : IsOpen S) : IsOpen (C.region S) := by
  have he : C.region S = (Subtype.val : C.U → M) '' ((fun z : C.U => (C.φ z).val) ⁻¹' S) := by
    ext p
    constructor
    · rintro ⟨hp,hp'⟩
      exact ⟨⟨p,hp⟩,hp',rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
  rw [he]
  exact C.U.isOpen.isOpenMap_subtype_val _ (hs.preimage (continuous_subtype_val.comp C.φ.continuous))

theorem region_point (hy : y ∈ S) : x ∈ C.region S :=
  ⟨C.source_point,by rwa [C.pointed]⟩

def inverseOn (hs : S ⊆ C.V) : ContinuousMap S (C.region S) where
  toFun z := ⟨(C.φ.symm ⟨z.val,hs z.property⟩).val,
    (C.φ.symm ⟨z.val,hs z.property⟩).property,by
      change (C.φ (C.φ.symm ⟨z.val,hs z.property⟩)).val ∈ S
      rw [C.φ.apply_symm_apply]
      exact z.property⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_subtype_val.comp (C.φ.symm.continuous.comp
      (continuous_subtype_val.subtype_mk (fun z => hs z.property)))) _

theorem inverseOn_chart (hs : S ⊆ C.V) (z : C.U) (hz : (C.φ z).val ∈ S) :
    (C.inverseOn hs ⟨(C.φ z).val,hz⟩).val = z.val := by
  change (C.φ.symm (C.φ z)).val = _
  rw [C.φ.symm_apply_apply]

theorem inverseOn_injective (hs : S ⊆ C.V) : Function.Injective (C.inverseOn hs) := by
  intro u v he
  have he' : (C.φ.symm ⟨u.val,hs u.property⟩).val = (C.φ.symm ⟨v.val,hs v.property⟩).val :=
    congrArg (fun z : C.region S => z.val) he
  have hx : (⟨u.val,hs u.property⟩ : C.V) = ⟨v.val,hs v.property⟩ :=
    C.φ.symm.injective (Subtype.ext he')
  exact Subtype.ext (congrArg (fun z : C.V => z.val) hx)

end PointedComparison

end Paper
end AncientKRF
end
