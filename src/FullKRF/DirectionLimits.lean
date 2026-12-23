import FullKRF.JetDirection
import FullKRF.FormCompact
import FullKRF.JetComposition

/-! # Bounded projected maps have limits and preserve the adjoint relation -/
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


abbrev Converges (f : Space d →ₗ[ℝ] Space k) (l : Filter ℕ) :=
  Tendsto (fun i => (U i).component (W i)) l (𝓝 f)

theorem lift_bounded (l : Filter ℕ) (x : Space d) : Bounded g l (fun i => (U i).L x) :=
  ⟨A.unitForm x x,metric_inner_self_nonneg A.unitMetric A.p x,
    Eventually.of_forall fun i => ((U i).sq x).le⟩

theorem component_limit {q : Ultrafilter ℕ} (H : Related g h q) :
    ∃ f, Converges U W f q := by
  apply linear_ultra (C := C.unitForm) (fun v hv => C.unitMetric.pos C.p v hv)
  intro x
  obtain ⟨K,_,hK⟩ := (H.bounded _).mp (lift_bounded U q x)
  exact ⟨K,hK.mono fun i hi => ((W i).contract _).trans hi⟩

theorem adjoint_limit [l.NeBot] (H : Related g h l)
    (hf : Converges U W f l) (hb : Converges W U bwd l) (x : Space d) (y : Space k) :
    C.unitForm (f x) y = A.unitForm x (bwd y) := by
  have ht := H.pair (lift_bounded U l x) ((H.bounded _).mpr (lift_bounded W l y))
  have h₁ := form_limit C.unitForm (apply_tendsto hf (tendsto_const_nhds (x := x)))
    (tendsto_const_nhds (x := y))
  have h₂ := form_limit A.unitForm (tendsto_const_nhds (x := x))
    (apply_tendsto hb (tendsto_const_nhds (x := y)))
  exact sub_eq_zero.mp (tendsto_nhds_unique
    ((h₁.sub h₂).congr' (Eventually.of_forall (fun i =>
      (U i).adjoint_difference (W i) x y))) ht)

theorem projected_eq [l.NeBot] {v w : ℕ → Space n} {x y : Space k}
    (hn : Null h l (fun i => v i - w i))
    (hv : Tendsto (fun i => (W i).P (v i)) l (𝓝 x))
    (hw : Tendsto (fun i => (W i).P (w i)) l (𝓝 y)) : x = y := by
  have hd : Tendsto (fun i => (W i).P (v i - w i)) l (𝓝 (x-y)) :=
    (hv.sub hw).congr' (Eventually.of_forall fun i => (map_sub (W i).P _ _).symm)
  have ht := form_limit C.unitForm hd hd
  have he := le_of_tendsto_of_tendsto ht hn (Eventually.of_forall fun i => (W i).contract _)
  exact sub_eq_zero.mp (by
    by_contra hf
    exact (not_lt_of_ge he) (C.unitMetric.pos C.p (x-y) hf))

end Rigidity.Jet

end Paper
end AncientKRF
end
