import KRFParallel.Equation
import DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import DifferentialGeometry.Geometry.Geodesic.MinimalTwistedGeodesic

/-! # Rotating a parallel field along a curve by the Kähler structure -/

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Geodesic.Equation
open DifferentialGeometry.Geometry.Connection.ParallelTransport.AlongCurve
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong

namespace AncientKRF.Cover
open Parallel
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

theorem parallel_at (hk : IsKahler g J) (x : M) : ParallelAt g J x := by
  let D := (Diffeomorph.refl I M ∞).toPartialDiffeomorph
  refine parallel_pullback (D := D) isOpen_univ (fun _ _ => trivial) ?_ hk ?_ (mem_univ x)
  · intro y _ v w
    change g.inner y v w = g.inner y (mfderiv I I id y v) (mfderiv I I id y w)
    rw [mfderiv_id]
    rfl
  · intro y _ v
    change mfderiv I I id y (J y v) = J y (mfderiv I I id y v)
    rw [mfderiv_id]
    rfl

omit [I.Boundaryless] [T2Space M] in
private theorem contraction (g : SmoothRiemannianMetric I M) (a : M) (v w y : E) :
    chartChristoffelContraction g a v w y = gamma g a y v w := by
  rw [gamma_apply]
  simp only [chartChristoffelContraction,chartCoord,Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

/-- Parallelism in the sense of H03 acts on smooth fields along arbitrary
curves, including the tangent of a geodesic. -/
theorem rotate_along (hk : IsKahler g J) {c : ℝ → M}
    (V : ∀ s, TangentSpace I (c s)) (t : ℝ)
    (hv : ContMDiffAt 𝓘(ℝ,ℝ) I.tangent ∞
      (fun s => (⟨c s,V s⟩ : TangentBundle I M)) t) :
    ContMDiffAt 𝓘(ℝ,ℝ) I.tangent ∞
      (fun s => (⟨c s,J (c s) (V s)⟩ : TangentBundle I M)) t ∧
    covDerivAlong g c (fun s => J (c s) (V s)) t = J (c t) (covDerivAlong g c V t) := by
  let a := c t
  let z := chartCurve (I := I) a c
  let A := matrix J a
  let W := fun s => J (c s) (V s)
  let X := chartRepAt (I := I) c V t
  have hx : a ∈ chartLeviCivitaGoodSet (I := I) a := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact mem_extChartAt_source _
  have ho : IsOpen (chartLeviCivitaGoodSet (I := I) a) := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact isOpen_extChartAt_source _
  have hp := parallel_at hk a
  obtain ⟨hc,hX⟩ := contMDiffAt_tangentField_iff (V := V) |>.mp hv
  have hz : ContDiffAt ℝ ∞ z t :=
    ((contMDiffAt_extChartAt' (chartLeviCivitaGoodSet_mem_chartAt_source hx)).comp t hc).contDiffAt
  have he : chartRepAt (I := I) c W t =ᶠ[𝓝 t] (fun s => A (z s) (X s)) := by
    filter_upwards [hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hx)] with s hs
    exact (matrix_vector J hs (V s)).symm
  constructor
  · apply (contMDiffAt_tangentField_iff (V := W)).mpr
    have hA : ContDiffAt ℝ ∞ A (z t) := hp.matrix_smooth hx
    exact ⟨hc,((hA.comp t hz).clm_apply hX).congr_of_eventuallyEq he⟩
  have hm := (hp.equation hx).comp_hasDerivAt t (hz.differentiableAt (by simp)).hasDerivAt
  have hd := (hm.clm_apply (hX.differentiableAt (by simp)).hasDerivAt).deriv
  have hinj : Function.Injective (trivToE I a a) :=
    Function.LeftInverse.injective (g := trivFromE I a a) (from_to hx)
  apply hinj
  change trivToE I a a (trivFromE I a a (chartCovDerivAlong g a c (chartRepAt c W t) t)) =
    trivToE I a a (J a (trivFromE I a a (chartCovDerivAlong g a c X t)))
  rw [← matrix_vector J hx,to_from hx,to_from hx,chartCovDerivAlong,chartCovDerivAlong,
    contraction,contraction,he.deriv_eq,he.eq_of_nhds]
  have hd' : deriv (fun s => A (z s) (X s)) t =
      action (gamma g a (z t)) (A (z t)) (deriv z t) (X t) + A (z t) (deriv X t) := hd
  rw [hd',action_apply,map_add]
  dsimp only [A,z,X,a,chartCurve]
  abel

end AncientKRF.Cover
end
