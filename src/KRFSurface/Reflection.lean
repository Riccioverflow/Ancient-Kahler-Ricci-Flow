import KRFSurface.Round
import DifferentialGeometry.Geometry.Metric.Sphere.Isometry.OrthogonalAction

/-! # Point symmetries of the round two-sphere -/
noncomputable section
open Manifold Module
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction

namespace AncientKRF.Surface
set_option maxHeartbeats 640000
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem reflection (p : TwoSphere) :
    ∃ s : TwoSphere ≃ₘ⟮𝓡 2,𝓡 2⟯ TwoSphere, s p = p ∧ Function.Involutive s ∧
      (∀ v : TangentSpace (𝓡 2) p, mfderiv (𝓡 2) (𝓡 2) s p v = -v) ∧
      ∀ x v w, roundInner (n := 2) (s x) (mfderiv (𝓡 2) (𝓡 2) s x v)
        (mfderiv (𝓡 2) (𝓡 2) s x w) = roundInner (n := 2) x v w := by
  let K := ℝ ∙ (p : EuclideanSpace ℝ (Fin 3))
  let s := sphereDiffeo (n := 2) K.reflection
  have hp : s p = p := Subtype.ext
    (Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _))
  refine ⟨s,hp,fun x => Subtype.ext (K.reflection_reflection _),?_,roundInner_sphereDiffeo _⟩
  intro v
  have ho : dIncl (n := 2) p v ∈ Kᗮ := by
    unfold K
    rw [← range_mvfderiv_subtypeVal (n := 2) p]
    exact ⟨v,rfl⟩
  let D (q : TwoSphere) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    dIncl (n := 2) q
  apply injective_mvfderiv_subtypeVal_sphere p
  change D p (mfderiv (𝓡 2) (𝓡 2) s p v) = D p (-v)
  calc
    _ = D (s p) (mfderiv (𝓡 2) (𝓡 2) s p v) :=
      congrArg (fun z => D z (mfderiv (𝓡 2) (𝓡 2) s p v)) hp.symm
    _ = K.reflection (D p v) := mfderiv_incl_sphereDiffeo K.reflection p v
    _ = -D p v := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg ho
    _ = _ := (map_neg (D p) v).symm

end AncientKRF.Surface
end
