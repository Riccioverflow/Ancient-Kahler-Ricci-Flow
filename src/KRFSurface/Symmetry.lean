import KRFSurface.Parallel
import KRFDescent.Cross
import KRFExperiment.Flow

/-! # Compact Hermitian symmetric spaces with fixed symmetries for the entire flow -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF
set_option maxHeartbeats 800000
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {F : AncientFlow I M} {J : TangentJ I M}

/-- The global holomorphic isometric involutions at the points are independent
of time. The differential at the fixed point is minus the identity. -/
def CompactHermitianSymmetric (F : AncientFlow I M) (J : TangentJ I M) : Prop :=
  CompactSpace M ∧ ConnectedSpace M ∧ F.Kahler J ∧
  ∀ p : M, ∃ s : M ≃ₘ⟮I,I⟯ M, s p = p ∧ Function.Involutive s ∧
    (∀ v : TangentSpace I p, mfderiv I I s p v = -v) ∧
    (∀ x v, mfderiv I I s x (J x v) = J (s x) (mfderiv I I s x v)) ∧
    ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) s = F.S.metric t

omit [SigmaCompactSpace M] in
theorem symmetry_holomorphic [PreconnectedSpace M] {g : SmoothRiemannianMetric I M}
    (hj : IsKahler g J) (s : M ≃ₘ⟮I,I⟯ M) {p : M} (hp : s p = p)
    (hd : ∀ v : TangentSpace I p, mfderiv I I s p v = -v)
    (hg : pullbackMetricCross g s = g) :
    ∀ x v, mfderiv I I s x (J x v) = J (s x) (mfderiv I I s x v) := by
  have hk := Descent.kahler_cross s hj
  rw [hg] at hk
  have he : Descent.cross s J p = J p := by
    ext v
    have h := Descent.cross_apply s J p v
    rw [hd,hd] at h
    let A (x : M) : E →ₗ[ℝ] E := J x
    change -Descent.cross s J p v = A (s p) (-v) at h
    rw [hp] at h
    exact neg_injective (h.trans (map_neg (J p) v))
  have eq := Parallel.kahler_unique hk hj he
  intro x v
  have hh := Descent.cross_apply s J x v
  rwa [eq] at hh

theorem compact_symmetric_of_involutions [CompactSpace M] [ConnectedSpace M]
    (hj : F.Kahler J)
    (hs : ∀ p : M, ∃ s : M ≃ₘ⟮I,I⟯ M, s p = p ∧ Function.Involutive s ∧
      (∀ v : TangentSpace I p, mfderiv I I s p v = -v) ∧
      ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) s = F.S.metric t) :
    CompactHermitianSymmetric F J := by
  refine ⟨inferInstance,inferInstance,hj,fun p => ?_⟩
  obtain ⟨s,hp,hi,hd,hg⟩ := hs p
  exact ⟨s,hp,hi,hd,symmetry_holomorphic (hj 0 le_rfl) s hp hd (hg 0 le_rfl),hg⟩

end AncientKRF
end
