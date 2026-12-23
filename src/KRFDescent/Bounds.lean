import KRFDescent.Complement
import KRFDescent.Curvature

/-! # Curvature descent on the orthogonal complement. -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField

namespace AncientKRF.Descent
open Product
set_option maxHeartbeats 900000
local notation "R" => 𝓘(ℝ,ℝ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

variable [I.Boundaryless]

omit [I.Boundaryless] in
theorem plane_pair (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    (planeMetric g).inner ((x,0),0) ((v,0),0) ((w,0),0) = g.inner x v w :=
  (horizontal_pair (g.prod (euclideanMetric (E := ℝ))) (x,0) 0 ((v,0),0) (w,0)).trans
    (horizontal_pair g x 0 (v,0) w)

theorem plane_ricci (g : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    metricRicciAt (planeMetric g) ((x,0),0) (vec2 ((v,0),0) ((w,0),0)) =
      metricRicciAt g x (vec2 v w) := by
  erw [metricRicciAt_apply_eq_ricciTensor,metricRicciAt_apply_eq_ricciTensor]
  exact (ricci_horizontal (g.prod (euclideanMetric (E := ℝ))) (x,0) 0 (v,0) (w,0)).trans
    (ricci_horizontal g x 0 v w)

theorem plane_paper (g : SmoothRiemannianMetric I M) (x : M)
    (u v w z : TangentSpace I x) :
    paperRm (planeMetric g) ((x,0),0) ((u,0),0) ((v,0),0) ((w,0),0) ((z,0),0) =
      paperRm g x u v w z :=
  (paper_horizontal (g.prod (euclideanMetric (E := ℝ))) (x,0) 0
    (u,0) (v,0) (w,0) (z,0)).trans (paper_horizontal g x 0 u v w z)

variable [CompleteSpace E]

theorem plane_scalar (g : SmoothRiemannianMetric I M) (p : (M × ℝ) × ℝ) :
    metricScalarAt (planeMetric g) p = metricScalarAt g p.1.1 :=
  (prod_scalar (g.prod (euclideanMetric (E := ℝ))) p).trans (prod_scalar g p.1)

theorem plane_norm (g : SmoothRiemannianMetric I M) (p : (M × ℝ) × ℝ) :
    rmNorm (planeMetric g) p = rmNorm g p.1.1 :=
  congrArg Real.sqrt ((normSq0S_metricRm04At_productReal
    (g.prod (euclideanMetric (E := ℝ))) p).trans (normSq0S_metricRm04At_productReal g p.1))

theorem bk_factor {g : SmoothRiemannianMetric I M}
    {A : TangentJ ((I.prod R).prod R) ((M × ℝ) × ℝ)}
    (k : IsKahler (planeMetric g) A) (r : Rotates A)
    (x : M) (b : BKAt (planeMetric g) A ((x,0),0)) :
    BKAt g (project (project A)) x := by
  apply (complexBK_iff ((kahler_factor k r).identities x)).mpr
  intro v w
  have eq := (complexBK_iff (k.identities _)).mp b ((v,0),0) ((w,0),0)
  unfold bisec at eq
  rw [restrict_complex k r x v,restrict_complex k r x w] at eq
  exact eq.trans_eq (plane_paper g x v _ w _)

end AncientKRF.Descent
