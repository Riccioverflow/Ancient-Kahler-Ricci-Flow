import KRFRank.SpectralJacobi
import KRFRank.ProjectionRank

/-! # Euclidean coordinates for both signs of the spectral reflection -/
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


namespace TwoPlanes.ParallelForm

local notation "Rk" => Module.finrank ℝ En

variable (D : ParallelForm g J) {x : M}
    {b : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → TangentSpace (𝓡 n) x}
    {ρ : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → ℝ}

def reflection : TangentReflection g := ⟨D.reflect⟩

theorem reflection_parallel [NeZero n] : D.reflection.Parallel := by
  let : NeZero (Module.finrank ℝ En) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  refine ⟨⟨D.involutive,fun h hu hv => D.orthogonal h hu hv⟩,?_,?_⟩
  · intro c γ hγ Y hy hp
    exact D.pure_derivative hγ hy hp
  intro γ hγ Y Z hY hZ hd
  exact D.jacobi hγ hY hZ hd

theorem projection_formula (hf : D.Frame x b ρ) {c : ℝ} (hc : c*c = 1)
    {k : ℕ} (e : Fin k ≃ {i : Fin Rk // D.sign (ρ i) = c}) (v : En) :
    ∑ j, g.inner x (b (e j)) v • b (e j) = D.reflection.project c x v := by
  apply hf.inner_ext
  intro i
  rw [TangentReflection.project_apply,TangentReflection.linear_apply]
  dsimp only [reflection]
  simp only [map_sum,map_smul,map_add,smul_eq_mul,hf.orth,D.reflect_frame hf]
  by_cases h : D.sign (ρ i) = c
  · let j := e.symm ⟨i,h⟩
    have he : (e j).val = i := congrArg Subtype.val (e.apply_symm_apply ⟨i,h⟩)
    rw [Finset.sum_eq_single j,he,ite_eq_left rfl,h,← mul_assoc c c,hc]
    · ring
    · intro l _ hn
      have hh : i ≠ (e l).val := by
        intro hi
        exact hn (e.injective (Subtype.ext (hi.symm.trans he.symm)))
      rw [ite_eq_right hh,mul_zero]
    simp
  have hneg : c * D.sign (ρ i) = -1 := by
    have hsq := D.sign_sq (ρ i)
    have ha : (D.sign (ρ i)-c)*(D.sign (ρ i)+c) = 0 := by nlinarith
    have hn := (mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr h)
    nlinarith
  rw [Finset.sum_eq_zero,← mul_assoc c,hneg]
  · ring
  intro j _
  have hh : i ≠ (e j).val := fun hi => h (hi.symm ▸ (e j).property)
  rw [ite_eq_right hh,mul_zero]

theorem rank_of_frames (hf : ∀ x, ∃ b, D.Frame x b ρ) {c : ℝ} (hc : c*c = 1) :
    D.reflection.HasRank c (Fintype.card {i : Fin Rk // D.sign (ρ i) = c}) := by
  intro x
  obtain ⟨f,he⟩ := hf x
  let e := (Fintype.equivFin {i : Fin Rk // D.sign (ρ i) = c}).symm
  have ho (i j) : g.inner x (f (e i)) (f (e j)) = if i = j then 1 else 0 := by
    simp only [he.orth,Subtype.val_inj,e.injective.eq_iff]
  obtain ⟨A,L,ha,hl⟩ := TangentReflection.coordinates (g := g) (x := x) (fun i => f (e i)) ho
  exact ⟨A,L,ha,fun v => (hl v).trans (D.projection_formula he hc e v)⟩

end TwoPlanes.ParallelForm
end AncientKRF
end
