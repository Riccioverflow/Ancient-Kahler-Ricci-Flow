import KRFRank.PlaneProjection

/-! # Linear coordinates on a distribution of fixed rank -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
namespace AncientKRF

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M]
  {J : TangentJ (𝓡 n) M}

open TwoPlanes
open Filter
open scoped Topology

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}

namespace TwoPlanes.TangentReflection

/-- The projection splits through Euclidean space of the same dimension at every point. -/
def HasRank (D : TangentReflection g) (c : ℝ) (k : ℕ) : Prop :=
  ∀ x, ∃ (A : En →L[ℝ] EuclideanSpace ℝ (Fin k)) (L : EuclideanSpace ℝ (Fin k) →L[ℝ] En),
    (∀ z, A (L z) = z) ∧ ∀ v, L (A v) = D.project c x v

omit [T2Space M] in
theorem coordinates {k : ℕ} {x : M} (b : Fin k → En)
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    ∃ (A : En →L[ℝ] EuclideanSpace ℝ (Fin k)) (L : EuclideanSpace ℝ (Fin k) →L[ℝ] En),
      (∀ z, A (L z) = z) ∧ ∀ v, L (A v) = ∑ i, g.inner x (b i) v • b i := by
  let A : En →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun v => WithLp.toLp 2 (fun i => g.inner x (b i) v)
      map_add' := fun y z => by ext i; simp
      map_smul' := fun r y => by ext i; simp }
  let L : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] En :=
    { toFun := fun y => ∑ i, y i • b i
      map_add' := fun y z => by simp only [PiLp.add_apply,add_smul,Finset.sum_add_distrib]
      map_smul' := fun r y => by
        simp only [PiLp.smul_apply,Finset.smul_sum,smul_smul,RingHom.id_apply,smul_eq_mul] }
  refine ⟨A.toContinuousLinearMap,L.toContinuousLinearMap,?_,fun v => rfl⟩
  intro z
  ext i
  change g.inner x (b i) (∑ j, z j • b j) = z i
  simp [map_sum,hb]

end TwoPlanes.TangentReflection
end AncientKRF
end
