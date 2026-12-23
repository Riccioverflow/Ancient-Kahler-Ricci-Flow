import KRFRank.MetricProduct
import KRFRank.ProjectionRank

/-! # Linear charts on the two complex lines -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] 
  {J : TangentJ (𝓡 n) M}


open TwoPlanes Rectangles
open Filter
open scoped Topology
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent


attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
variable {g : SmoothRiemannianMetric (𝓡 n) M}

local notation "V₂" => EuclideanSpace ℝ (Fin 2)
namespace TwoPlanes.PlaneOrder
variable {D : PlaneOrder g J} {c : ℝ} {m : M → M → M}


omit [T2Space M]

theorem plane_coordinates (x : M) (u v : En)
    (hu : g.inner x u u = 1) (hv : g.inner x v v = 1) (huv : g.inner x u v = 0) :
    ∃ (A : En →L[ℝ] V₂) (L : V₂ →L[ℝ] En), (∀ z, A (L z) = z) ∧
      ∀ y, L (A y) = g.inner x u y • u + g.inner x v y • v := by
  let A : En →ₗ[ℝ] V₂ :=
    { toFun := fun y => !₂[g.inner x u y,g.inner x v y]
      map_add' := fun y z => by ext i; fin_cases i <;> simp
      map_smul' := fun r y => by ext i; fin_cases i <;> simp }
  let L : V₂ →ₗ[ℝ] En :=
    { toFun := fun y => y 0 • u + y 1 • v
      map_add' := fun y z => by simp only [PiLp.add_apply,add_smul]; abel
      map_smul' := fun r y => by simp only [PiLp.smul_apply,smul_add,smul_smul,RingHom.id_apply,smul_eq_mul] }
  refine ⟨A.toContinuousLinearMap,L.toContinuousLinearMap,?_,fun y => rfl⟩
  intro z
  have hvu := (g.symm x v u).trans huv
  change (!₂[g.inner x u (z 0 • u + z 1 • v),g.inner x v (z 0 • u + z 1 • v)] : V₂) = z
  ext i
  fin_cases i <;> simp [hu,hv,huv,hvu]

theorem project_frame (D : PlaneOrder g J) (hd : Module.finrank ℝ En = 4)
    (hc : c*c = 1) : D.reflection.HasRank c 2 := by
  intro x
  obtain ⟨e,he,hf⟩ := D.frame x
  have hs : c = 1 ∨ c = -1 := by
    have h' : (c-1)*(c+1) = 0 := by nlinarith
    exact (mul_eq_zero.mp h').imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases hs with rfl|rfl
  · obtain ⟨A,L,ha,hl⟩ := plane_coordinates (g := g) x (e 0) (e 1)
      (by simp [he.orth]) (by simp [he.orth]) (by norm_num [he.orth])
    refine ⟨A,L,ha,fun y => (hl y).trans ?_⟩
    apply he.toAdapted.inner_ext hd
    intro i
    rw [TangentReflection.project_apply,TangentReflection.linear_apply]
    dsimp only [reflection]
    simp only [map_smul,map_add,D.reflect_frame he hf,smul_eq_mul]
    fin_cases i <;> norm_num [signPlane,firstPlane,he.orth] <;> ring
  obtain ⟨A,L,ha,hl⟩ := plane_coordinates (g := g) x (e 2) (e 3)
    (by simp [he.orth]) (by simp [he.orth]) (by norm_num [he.orth])
  refine ⟨A,L,ha,fun y => (hl y).trans ?_⟩
  apply he.toAdapted.inner_ext hd
  intro i
  rw [TangentReflection.project_apply,TangentReflection.linear_apply]
  dsimp only [reflection]
  simp only [map_smul,map_add,D.reflect_frame he hf,smul_eq_mul]
  fin_cases i <;> norm_num [signPlane,firstPlane,he.orth] <;> ring

end TwoPlanes.PlaneOrder
end AncientKRF
end
