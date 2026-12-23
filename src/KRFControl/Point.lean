import KRFControl.Metric

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric.TensorInner
open TensorNabla.Iterated

namespace AncientKRF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

namespace Harnack
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.RicciFlow DifferentialGeometry.Analysis.Multilinear.Alternating
variable {S : SolutionFamily (I := I) (M := M)} {κ : ℝ}
open DifferentialGeometry.Analysis.TimeInterval DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

local notation "N" => Module.finrank ℝ E
local notation "Idx" => Fin (Module.finrank ℝ E)

def mBar (g : SmoothRiemannianMetric I M) (x : M) : Form (TangentSpace I x) :=
  cur2 (hamiltonMbarAt g x).toMultilinearMap

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem mBar_eval (g : SmoothRiemannianMetric I M) (x : M) (w v : TangentSpace I x) :
    mBar g x w v = hamiltonMbarAt g x (vec2 w v) :=
  cur2_eval (hamiltonMbarAt g x).toMultilinearMap w v (vec2 w v) rfl rfl

omit [I.Boundaryless] in
theorem mForm_decompose (g : SmoothRiemannianMetric I M) (x : M) (w : TangentSpace I x)
    {a t : ℝ} (ht : a < t) :
    mForm (clock a t) g x w w =
      mBar g x w w + (t-a)⁻¹ / 2 * ricciTensor g x w w := by
  rw [mForm_eval,mBar_eval,hamiltonMAt,add_apply,Tensor0SSpace.smul_apply,
    clock_elapsed ht,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor]
  simp only [smul_eq_mul,div_eq_mul_inv,mul_inv]
  ring

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem k_component (g : SmoothRiemannianMetric I M) (x : M)
    (e : Module.Basis Idx ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (i j k l : Idx) :
    |kForm g x (e i) (e j) (e k) (e l)| ≤ rmNorm g x := by
  let m : Fin 4 → Idx := ![i,j,k,l]
  have hv : vec4 (e i) (e j) (e k) (e l) = fun p => e (m p) := by
    funext p; fin_cases p <;> rfl
  rw [kForm_eval,paperRm,abs_neg,metricRm04StandardAt,tensor04StandardAt,hv]
  unfold rmNorm
  rw [normSq0S_identity_eq_sum_sq (I := I) g x 4 e
    (metricInverseInBasis_identity_of_orthonormal g e he)]
  simp only [TensorField.Coordinates.component0S_apply]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum
    (f := fun p : Fin 4 → Idx => (metricRm04At g x (fun q => e (p q)))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ m))

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [CompleteSpace E] in
theorem controlled {x : M} (h : IsKahler g J)
    (e : Module.Basis Idx ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0) (w : TangentSpace I x) :
    Controlled e w (Real.sqrt (g.inner x w w)) :=
  controlled_of_inner (euclidean h x) (fun i => by rw [ip_eval,he]; simp)
    (frame_represents g x e he w)

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
theorem k_vector {x : M} (h : IsKahler g J)
    (e : Module.Basis Idx ℝ (TangentSpace I x))
    (he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0)
    {w : TangentSpace I x} (hw : g.inner x w w = 1) (v : TangentSpace I x) :
    |kForm g x w v w v| ≤ (N : ℝ)^4 * rmNorm g x * g.inner x v v := by
  have h1 : Controlled e w 1 := by simpa only [hw,Real.sqrt_one] using controlled h e he w
  have h2 := bound_four h1 (controlled h e he v) (kForm g x) (k_component g x e he)
  simpa only [Fintype.card_fin,Real.sq_sqrt (show 0 ≤ g.inner x v v from
    (euclidean h x).nonneg v)] using h2

end Harnack
end AncientKRF
