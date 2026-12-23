import KRFParallel.Connection
import KRFParallel.Pullback

/-!
# A common trivialization for all comparison metrics

The chart is fixed by its centre a in the limit manifold. None of the
coordinate maps in this file depends on a Riemannian metric.
-/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
namespace AncientKRF.Parallel
set_option maxHeartbeats 950000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {a x : M}

variable (I) in
def vector (a : M) (Y : ∀ z : M, TangentSpace I z) : E → E :=
  chartESectionRepr (I := I) a Y ∘ (extChartAt I a).symm

variable (I) in
def fixed (a : M) (w : E) (x : M) : TangentSpace I x :=
  trivFromE I a x w

theorem from_to (hx : x ∈ chartLeviCivitaGoodSet (I := I) a) (w : TangentSpace I x) :
    trivFromE I a x (trivToE I a x w) = w :=
  (trivializationAt E (TangentSpace I) a).symmL_continuousLinearMapAt
    (R := ℝ) (chartLeviCivitaGoodSet_mem_baseSet hx) w

theorem to_from (hx : x ∈ chartLeviCivitaGoodSet (I := I) a) (w : E) :
    trivToE I a x (trivFromE I a x w) = w :=
  (trivializationAt E (TangentSpace I) a).continuousLinearMapAt_symmL
    (R := ℝ) (chartLeviCivitaGoodSet_mem_baseSet hx) w

theorem vector_at (hx : x ∈ chartLeviCivitaGoodSet (I := I) a)
    (Y : ∀ z : M, TangentSpace I z) :
    vector I a Y (extChartAt I a x) = trivToE I a x (Y x) := by
  unfold vector
  rw [Function.comp_apply,(extChartAt I a).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source hx)]
  rfl

theorem vector_smooth_iff (hx : x ∈ chartLeviCivitaGoodSet (I := I) a)
    (Y : ∀ z : M, TangentSpace I z) :
    ContMDiffAt I I.tangent ∞ (T% Y) x ↔
    ContDiffAt ℝ ∞ (vector I a Y) (extChartAt I a x) := by
  have hs := chartLeviCivitaGoodSet_mem_extChartAt_source hx
  have ht := chartLeviCivitaGoodSet_extChartAt_mem_interior hx
  have hb := chartLeviCivitaGoodSet_mem_baseSet hx
  rw [contMDiffAt_section_iff_chartE I a Y hb]
  constructor
  · intro h
    have h' : ContMDiffAt I 𝓘(ℝ,E) ∞ (chartESectionRepr (I := I) a Y)
        ((extChartAt I a).symm (extChartAt I a x)) := by
      rw [(extChartAt I a).left_inv hs]
      exact h
    have hi : ContMDiffAt 𝓘(ℝ,E) I ∞ (extChartAt I a).symm (extChartAt I a x) :=
      (contMDiffWithinAt_extChartAt_symm_target a (interior_subset ht)).contMDiffAt
        (mem_interior_iff_mem_nhds.mp ht)
    exact (h'.comp _ hi).contDiffAt
  · intro h
    have hc : ContMDiffAt I 𝓘(ℝ,E) ∞ (extChartAt I a) x :=
      contMDiffAt_extChartAt' (chartLeviCivitaGoodSet_mem_chartAt_source hx)
    apply (h.contMDiffAt.comp _ hc).congr_of_eventuallyEq
    filter_upwards [(isOpen_extChartAt_source (I := I) a).mem_nhds hs] with z hz
    simp only [vector,Function.comp_apply,(extChartAt I a).left_inv hz]

variable [FiniteDimensional ℝ E]

def matrix (K : TangentJ I M) (a : M) (y : E) : End E :=
  let x := (extChartAt I a).symm y
  (trivToE I a x).comp ((K x).toContinuousLinearMap.comp (trivFromE I a x))

theorem matrix_at (K : TangentJ I M) (hx : x ∈ chartLeviCivitaGoodSet (I := I) a) (w : E) :
    matrix K a (extChartAt I a x) w = trivToE I a x (K x (trivFromE I a x w)) := by
  unfold matrix
  rw [(extChartAt I a).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source hx)]
  rfl

theorem matrix_vector (K : TangentJ I M)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) a) (w : TangentSpace I x) :
    matrix K a (extChartAt I a x) (trivToE I a x w) = trivToE I a x (K x w) := by
  rw [matrix_at K hx,from_to hx]

theorem matrix_fixed (K : TangentJ I M) (a : M) (w : E) :
    vector I a (fun z => K z (fixed I a w z)) = fun y => matrix K a y w := rfl

theorem matrix_limit {ι : Type*} {l : Filter ι} {K : ι → TangentJ I M} {J : TangentJ I M}
    (h : ∀ x w, Tendsto (fun i => K i x w) l (𝓝 (J x w))) (a : M) (y w : E) :
    Tendsto (fun i => matrix (K i) a y w) l (𝓝 (matrix J a y w)) := by
  let z := (extChartAt I a).symm y
  exact ((trivToE I a z).continuous.tendsto _).comp (h z (trivFromE I a z w))

theorem vector_nabla [T2Space M] (g : SmoothRiemannianMetric I M)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) a) {Y : ∀ z : M, TangentSpace I z}
    (hY : ContMDiffAt I I.tangent ∞ (T% Y) x) (u : TangentSpace I x) :
    trivToE I a x ((leviCivitaConnection g) Y x u) =
    fderiv ℝ (vector I a Y) (extChartAt I a x) (trivToE I a x u) +
      gamma g a (extChartAt I a x) (trivToE I a x u) (vector I a Y (extChartAt I a x)) := by
  rw [leviCivitaConnection_chart_apply g a hx (hY.mdifferentiableAt (by simp)),
    chartLeviCivita_apply g a Y hx,to_from hx,vector_at hx,gamma_correction]
  rfl

variable [I.Boundaryless]

omit [FiniteDimensional ℝ E] in
theorem inverse_good {y : E} (hy : y ∈ region I a) :
    (extChartAt I a).symm y ∈ chartLeviCivitaGoodSet (I := I) a := by
  rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
  exact (extChartAt I a).map_target (interior_subset hy)

omit [FiniteDimensional ℝ E] in
theorem fixed_vector (hx : x ∈ chartLeviCivitaGoodSet (I := I) a) (w : E) :
    vector I a (fixed I a w) =ᶠ[𝓝 (extChartAt I a x)] fun _ => w := by
  filter_upwards [isOpen_interior.mem_nhds (chartLeviCivitaGoodSet_extChartAt_mem_interior hx)]
    with y hy
  exact to_from (inverse_good hy) w

omit [FiniteDimensional ℝ E] in
theorem fixed_smooth (hx : x ∈ chartLeviCivitaGoodSet (I := I) a) (w : E) :
    ∀ᶠ z in 𝓝 x, ContMDiffAt I I.tangent ∞ (T% (fixed I a w)) z := by
  have ho : IsOpen (chartLeviCivitaGoodSet (I := I) a) := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact isOpen_extChartAt_source _
  filter_upwards [ho.mem_nhds hx] with z hz
  exact (vector_smooth_iff hz _).mpr (contDiffAt_const.congr_of_eventuallyEq (fixed_vector hz w))

theorem matrix_product (K : TangentJ I M)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) a) (Y : ∀ z : M, TangentSpace I z) :
    vector I a (fun z => K z (Y z)) =ᶠ[𝓝 (extChartAt I a x)]
      (fun y => matrix K a y (vector I a Y y)) := by
  filter_upwards [isOpen_interior.mem_nhds (chartLeviCivitaGoodSet_extChartAt_mem_interior hx)]
    with y hy
  have h := matrix_vector K (inverse_good hy) (Y ((extChartAt I a).symm y))
  rw [(extChartAt I a).right_inv (interior_subset hy)] at h
  exact h.symm

end AncientKRF.Parallel
