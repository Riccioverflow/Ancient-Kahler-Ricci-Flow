import FullKRF.UniformBall
import FullKRF.ProjectionLimit

/-! # Uniform tangent estimates in every matched component on the unit ball -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality

namespace AncientKRF
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {κ b t : ℝ}

open CurvatureTrace Rigidity
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

open PointedFactor

namespace Rigidity.Jet
variable {d k : ℕ} {A : PointedFactor.{u} d κ} {C : PointedFactor.{u} k b}
    
open TensorNorm

variable {g h : ℕ → Jet (Space n)} {r a : ℕ → ℝ} {l : Filter ℕ}
    (U : ∀ i, Direction (g i) A (r i)) (W : ∀ i, Direction (h i) C (a i))
    {f : Space d →ₗ[ℝ] Space k} {bwd : Space k →ₗ[ℝ] Space d}
    {s : ℝ}


variable {q : Ultrafilter ℕ} {δ : ℝ}

theorem unit_pos (A : PointedFactor.{u} d κ) (v : Space d) (hv : v ≠ 0) :
    0 < A.unitForm v v := A.unitMetric.pos A.p v hv

theorem ambient_estimate (H : Related g h q) (hδ : 0 < δ) :
    ∀ᶠ i in q, ∀ v, |(h i).Q ((U i).L v) - A.unitForm v v| ≤ δ * A.unitForm v v := by
  refine uniform_quadratic (unit_pos A) (F := fun i v => (h i).Q ((U i).L v)) ?_ ?_
  · intro i c v
    simp only [Q,map_smul,LinearMap.smul_apply,smul_eq_mul,pow_two,mul_assoc]
  intro v x hv _
  have h₀ : Bounded g q (fun i => (U i).L (v i)) :=
    ⟨1,zero_le_one,hv.mono fun i hi => ((U i).sq _).trans_le hi⟩
  have ht := (H.metric _ h₀).abs
  rw [abs_zero] at ht
  simpa only [Direction.sq] using ht.eventually (ge_mem_nhds hδ)

theorem projected_estimate {F : A.Identification C}
    (hf : Converges U W F.L.toLinearMap q) (hδ : 0 < δ) :
    ∀ᶠ i in q, ∀ v, |C.unitForm ((U i).component (W i) v) ((U i).component (W i) v)
      - A.unitForm v v| ≤ δ * A.unitForm v v := by
  refine uniform_quadratic (unit_pos A) (F := fun i v =>
    C.unitForm ((U i).component (W i) v) ((U i).component (W i) v)) ?_ ?_
  · intro i c v
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,pow_two,mul_assoc]
  intro v x _ hv
  have ht := ((form_limit C.unitForm (apply_tendsto hf hv) (apply_tendsto hf hv)).sub
    (form_limit A.unitForm hv hv)).abs
  simp only [LinearEquiv.coe_coe,F.metric,sub_self,abs_zero] at ht
  exact ht.eventually (ge_mem_nhds hδ)

theorem form_estimate {F : A.Identification C}
    (hf : Converges U W F.L.toLinearMap q) (hδ : 0 < δ) :
    ∀ᶠ i in q, ∀ v, A.unitForm v v ≤ 1 → ∀ w, A.unitForm w w ≤ 1 →
      |C.unitForm (C.complex ((U i).component (W i) v)) ((U i).component (W i) w)
        - A.unitForm (A.complex v) w| ≤ δ := by
  apply uniform_two (unit_pos A)
  intro v w x y hv hw
  have ht := ((form_limit C.unitForm (apply_tendsto (tendsto_const_nhds (x := C.complex))
    (apply_tendsto hf hv)) (apply_tendsto hf hw)).sub (form_limit A.unitForm
      (apply_tendsto (tendsto_const_nhds (x := A.complex)) hv) hw)).abs
  simp only [LinearEquiv.coe_coe,← F.hol,F.metric,sub_self,abs_zero] at ht
  exact ht.eventually (ge_mem_nhds hδ)

end Rigidity.Jet

end Paper
end AncientKRF
end
