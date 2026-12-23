import FullKRF.ObcJacobi
import FullKRF.ObcPencil
import KRFRank.HermitianContraction

/-! # The trace bound at a penalized contact pair -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Paper.Orthogonal
open TwoPlanes
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "Vx" => TangentSpace I x
local notation "j" => J x
variable {T : TangentSpace I x → TangentSpace I x → TangentSpace I x → TangentSpace I x → ℝ} {α δ : ℝ}


variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {e : Module.Basis ι ℝ (TangentSpace I x)}

/-- The terms from both components of the Hermitian pairing cancel
in the trace. No assumption about the angle of u and v is needed. -/
theorem Contact.anti_nonnegative (h : Contact g J T u v α)
    (he : ∀ i k, g.inner x (e i) (e k) = if i = k then 1 else 0) :
    0 ≤ antiTrace T (j) e u v := by
  let coord (z : Vx) (i : ι) := g.inner x (e i) z
  let vec (a : ι → ℝ) := ∑ i, a i • e i
  have hv (z : Vx) : vec (coord z) = z := orth_coordinates e he z
  have hn (a : ι → ℝ) : vec (-a) = -vec a := by
    simp only [vec,Pi.neg_apply,neg_smul,Finset.sum_neg_distrib]
  have hd (z : Vx) (a : ι → ℝ) : Blocks.dot (coord z) a = g.inner x (vec a) z := by
    simp only [Blocks.dot,coord,vec,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hq (a b : ι → ℝ) :
      (lifted T (j) e u v).eval a b = quad T (j) u v (vec a) (vec b) :=
    lifted_eval h.tensor h.hom e u v a b
  rw [← lifted_pairing h.tensor]
  apply Blocks.two_squares _ α (coord v) (coord u) (coord (-j v)) (coord (j u))
    (lifted_symmetric h.tensor h.hom _ _ _)
  · rw [hq,hn,hv,hv,null_real h.tensor]
  · rw [hq,hn,hv,hv,neg_neg,null_imag h.tensor]
  · rw [hd,hd,hn,hv,hv,neg_neg,g.symm x (j u) v,g.symm x (j v) u,turn h.kahler]
    ring
  · intro a b
    rw [hq,hd,hd,hd,hd,map_neg,neg_add_eq_sub]
    exact h.averaged (vec a) (vec b)

end AncientKRF.Paper.Orthogonal
end
