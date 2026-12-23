import KRFRadius.Chart
import KRFRadius.Gronwall
import KRFSplitting.Eigen
import DifferentialGeometry.Geometry.Exponential.Flat.ExpCovering
import KRFDescent.Cross
import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
import DifferentialGeometry.Geometry.Comparison.Variation.Covariant.ChainRule
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF
namespace Whole
open Radius
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {κ : ℝ}

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace
attribute [local instance] measurableE borelE
local notation "N" => Module.finrank ℝ E
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M]

set_option maxHeartbeats 850000
/-- A complete flat slice that satisfies the scalar-ball condition at all radii
has infinite injectivity radius at every point. No assumption on π₁ is used. -/
theorem infinite_radius (hE : IsMetricNorm (I := I) g)
    (hn : SliceNoncollapsed g κ) (hj : IsKahler g J) (hb : ∀ y, BKAt g J y)
    (hz : ∀ x, metricScalarAt g x = 0) (p : M) :
    Comparison.InjectivityRadius.intrinsicInjRadius g hE p = ⊤ := by
  by_contra hfin
  let r := Comparison.InjectivityRadius.intrinsicInjRadius g hE p
  let D := r.toReal + 1
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨s,hs,ratio⟩ := Radius.scale E hd hn.1
  obtain ⟨K,hk,hpi,he⟩ := Radius.curvature_scale N (show 0 < 8*s by linarith)
  have hrm : ∀ y, riemannianEDist I p y < ENNReal.ofReal (8*s) → rmNorm g y ≤ K := by
    intro y _
    have h := (pointwise_pinching hj y (hb y)).2
    rw [hz, mul_zero] at h
    exact h.trans hk.le
  have ric : BonnetMyers.RicciBoundedBelow g (-(((N - 1 : ℕ) : ℝ) * (0:ℝ)^2)) := by
    intro y v
    simpa [metricRicciAt_apply_eq_ricciTensor] using ricci_nonneg hj y (hb y) v
  have vol := hn.2 p s (hd.trans hs) (fun y _ => by rw [hz]; positivity)
  simp only [riemannianBallOf, riemannianEDistOf_eq_riemannianEDist g hE] at vol
  have inj := intrInj_ge_vol_of_ball g hE p (ρ:=8*s) (R:=8*s) (r₀:=s) (s:=s) (q:=0)
    hk (by linarith) le_rfl hpi hrm he (by linarith) (by linarith) (by linarith)
    (by linarith) le_rfl ric vol
  have hlt : ENNReal.ofReal D < r := lt_of_lt_of_le ratio inj
  have gt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr hlt
  rw [ENNReal.toReal_ofReal hd.le] at gt
  exact (lt_irrefl r.toReal) (lt_trans (lt_add_one _) gt)

theorem injective (hE : IsMetricNorm (I := I) g)
    (hn : SliceNoncollapsed g κ) (hj : IsKahler g J) (hb : ∀ y, BKAt g J y)
    (hz : ∀ x, metricScalarAt g x = 0) (p : M) :
    Function.Injective (intrinsicFramedExp g hE p) := by
  intro u v huv
  let D := max ‖u‖ ‖v‖ + 1
  have hi : ENNReal.ofReal D < Comparison.InjectivityRadius.intrinsicInjRadius g hE p := by
    rw [infinite_radius hE hn hj hb hz p]
    exact ENNReal.ofReal_lt_top
  apply Comparison.InjectivityRadius.intrinsicInjOn_ball g hE p hi _ _ huv
  · simpa [D] using (lt_add_of_le_of_pos (le_max_left ‖u‖ ‖v‖) zero_lt_one)
  · simpa [D] using (lt_add_of_le_of_pos (le_max_right ‖u‖ ‖v‖) zero_lt_one)

end Whole
end AncientKRF
end

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF
namespace Whole
open Radius
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {κ : ℝ}

open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

set_option maxHeartbeats 1400000

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem curvature_zero (hj : IsKahler g J) (hb : ∀ y, BKAt g J y)
    (hz : ∀ x, metricScalarAt g x = 0) (p : M) (u v w : TangentSpace I p) :
    riemannOp (leviCivitaConnection g) p u v w = 0 := by
  have ht := (scalar_zero_iff_flat hj p (hb p)).mp (hz p)
  apply inner_ext_at g p
  intro z
  rw [g.symm p _ z, g.symm p 0 z, map_zero, ← eq_inner_riem]
  rw [metricRm04StandardAt, ht, tensor04StandardAt]
  rfl

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup TensorField.tangentSpaceNormedSpace
variable [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M]

/-- The unframed exponential identifies M with a single tangent space
as a Riemannian manifold. Its derivative pulls every inner product back
to the one at p. The target may have arbitrary initial topology. -/
theorem tangent_model (hg : RiemannianMetricComplete g) (hn : SliceNoncollapsed g κ)
    (hj : IsKahler g J) (hb : ∀ y, BKAt g J y) (hz : ∀ x, metricScalarAt g x = 0) (p : M) :
    ∃ e : E ≃ₘ⟮𝓘(ℝ, E), I⟯ M, e 0 = p ∧
      ∀ u v w : E, g.inner (e u) (mfderiv 𝓘(ℝ, E) I e u v) (mfderiv 𝓘(ℝ, E) I e u w) =
        g.inner p v w := by
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let _ : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := inferInstance
  let _ : CompleteSpace M := hg.complete
  let hE : IsMetricNorm (I := I) g := fun x w =>
    tensor0SBundle_enorm_eq_riemannianBundle_enorm g x w
  let f := fun z : E => expMapIntrinsic g hE p (show TangentSpace I p from z)
  obtain ⟨hlocal,hisom,_,hsurj⟩ :=
    Exponential.Flat.flat_expMapIntrinsic_isLocalIsometry_isCoveringMap g hE
      (curvature_zero hj hb hz) p
  have hinj : Function.Injective f := by
    intro u v
    obtain ⟨a,rfl⟩ := (intrinsicFrameCLE g p).surjective u
    obtain ⟨b,rfl⟩ := (intrinsicFrameCLE g p).surjective v
    intro heq
    exact congrArg (intrinsicFrameCLE g p) (injective hE hn hj hb hz p heq)
  refine ⟨hlocal.diffeomorphOfBijective ⟨hinj,hsurj⟩, expMapIntrinsic_zero g hE p, ?_⟩
  intro u v w
  exact (hisom u v w).trans (hE.inner_eq p v w)

end Whole
end AncientKRF
end

/-! # Stationarity on a flat ancient flow, including the terminal slice -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.SolutionBasic

namespace AncientKRF
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {κ : ℝ}

theorem Whole.ricci_zero (hj : IsKahler g J) (hb : ∀ y, BKAt g J y)
    (hz : ∀ x, metricScalarAt g x = 0) (p : M) (u v : TangentSpace I p) :
    metricRicciAt g p (vec2 u v) = 0 := by
  let e := smoothOrthoFrameBasis g p
  have he (i j : Fin (Module.finrank ℝ E)) :
      g.inner p (e i) (e j) = if i = j then 1 else 0 := by
    let _ : NeZero (Module.finrank ℝ E) :=
      ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
    simp only [e, smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_orthonormal_at_center g p i j
  rw [metricRicciAt_apply_eq_ricciTensor, ricciTensor_eq_orthonormal_trace g p u v e he]
  apply Finset.sum_eq_zero
  intro i _
  rw [Whole.curvature_zero hj hb hz, map_zero]
  rfl

variable [SigmaCompactSpace M] {F : AncientFlow I M}

theorem AncientFlow.KappaSolution.static (h : F.KappaSolution J κ)
    (hz : ∀ t ≤ 0, ∀ x, F.S.scalar t x = 0) {t : ℝ} (ht : t ≤ 0) :
    F.S.metric t = F.S.metric 0 := by
  apply SmoothRiemannianMetric.ext_inner
  intro x u v
  let f := fun s => (F.S.metric s).inner x u v
  have hd (s : ℝ) (hs : s ∈ Iic (0:ℝ)) : HasDerivWithinAt f 0 (Iic 0) s := by
    have e := F.equation s hs x u v
    rw [Whole.ricci_zero (h.kahler s hs) (h.bk s hs) (hz s hs),mul_zero] at e
    exact e
  refine (convex_Iic (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := f) (fun s hs => (hd s hs).differentiableWithinAt) ?_ ht Set.self_mem_Iic
  intro s hs
  rw [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Iic _ s hs)]
  simp

end AncientKRF
end

noncomputable section
open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Comparison
open DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius
open DifferentialGeometry.Geometry.Comparison.Volume.Bishop
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.Coordinates
open DifferentialGeometry.Geometry.Metric.TensorInner.Tangent
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace AncientKRF
namespace Whole
open Radius
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M} {κ : ℝ}

open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic

set_option maxHeartbeats 1400000

open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
variable [CompleteSpace E] [T2Space (TangentBundle I M)] [ConnectedSpace M]

theorem euclidean_model (hg : RiemannianMetricComplete g) (hn : SliceNoncollapsed g κ)
    (hj : IsKahler g J) (hb : ∀ y, BKAt g J y) (hz : ∀ x, metricScalarAt g x = 0) (p : M) :
    ∃ e : E ≃ₘ⟮𝓘(ℝ, E), I⟯ M, e 0 = p ∧
      pullbackMetricCross g e = euclideanMetric (E := E) := by
  obtain ⟨e,he,hm⟩ := tangent_model hg hn hj hb hz p
  let L := intrinsicFrameCLE g p
  let a : E ≃ₘ[ℝ] E := L.toDiffeomorph
  refine ⟨a.trans e,?_,?_⟩
  · change e (L 0) = p
    rw [map_zero,he]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [pullbackMetricCross_inner]
  have hder (z : E) : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x z = L z := by
    rw [mfderiv_eq_fderiv]
    change (fderiv ℝ (⇑L) x) z = L z
    rw [L.hasFDerivAt.fderiv]
    rfl
  have c : mfderiv 𝓘(ℝ,E) I (a.trans e) x =
      (mfderiv 𝓘(ℝ,E) I e (a x)).comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x) :=
    mfderiv_comp x (e.mdifferentiable (by simp) _) (a.mdifferentiable (by simp) _)
  rw [c]
  change g.inner (e (a x)) (mfderiv 𝓘(ℝ,E) I e (a x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x v))
    (mfderiv 𝓘(ℝ,E) I e (a x) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) a x w)) = _
  erw [hder v, hder w]
  exact (hm (a x) (L v) (L w)).trans (NormalCoordinates.normalFrame_inner g p v w)

end Whole
end AncientKRF
end

/-! # A parallel complex structure on Euclidean space is constant. -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation.Covariant

namespace AncientKRF.Whole
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
local notation "R" => 𝓘(ℝ,E)
set_option maxHeartbeats 850000

set_option backward.isDefEq.respectTransparency false in
theorem velocity (γ : ℝ → E) (W : ℝ → E) (t : ℝ) :
    covDerivAlong (euclideanMetric (E := E)) γ W t = deriv W t := by
  have a : chartRepAt (I := R) γ W t = W := by
    funext s
    rw [chartRepAt_apply, TangentBundle.continuousLinearMapAt_model_space]
    rfl
  rw [covDerivAlong_def, chartCovDerivAlong_def, a,
    chartChristoffelContraction_euclideanMetric, add_zero, TangentBundle.symmL_model_space]
  rfl

theorem constant_structure {J : TangentJ R E} (h : IsKahler (euclideanMetric (E := E)) J)
    (x v : E) : J x v = (show E from J 0 v) := by
  let γ := fun t : ℝ => t • x
  have hg : ContMDiff 𝓘(ℝ,ℝ) R ∞ γ :=
    contMDiff_iff_contDiff.mpr (contDiff_id.smul contDiff_const)
  let V := fun z : E => (show TangentSpace R z from v)
  let W := fun z : E => J z (V z)
  have hv : ContMDiff R ((𝓘(ℝ,E)).prod 𝓘(ℝ,E)) ∞ (T% V) :=
    contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const
  have hw : ContMDiff R ((𝓘(ℝ,E)).prod 𝓘(ℝ,E)) ∞ (T% W) := h.smooth V hv
  have hf : Differentiable ℝ (fun t => (show E from W (γ t))) :=
    ((contMDiff_vectorSpace_iff_contDiff.mp hw).comp
      (contMDiff_iff_contDiff.mp hg)).differentiable (by simp)
  have hd (t : ℝ) : deriv (fun t => (show E from W (γ t))) t = 0 := by
    have hw' := covDerivAlong_restrict_eq_leviCivita (euclideanMetric (E := E))
      γ W t hg (hw.mdifferentiable (by simp) _)
    have hv' := covDerivAlong_restrict_eq_leviCivita (euclideanMetric (E := E))
      γ V t hg (hv.mdifferentiable (by simp) _)
    have hw'' := (velocity γ (fun r => W (γ r)) t).symm.trans hw'
    have hv'' := (velocity γ (fun r => V (γ r)) t).symm.trans hv'
    change deriv (fun _ : ℝ => v) t = _ at hv''
    rw [deriv_const'] at hv''
    exact hw''.trans ((h.parallel V hv _ _).trans ((congrArg (J (γ t)) hv''.symm).trans (map_zero _)))
  have he := is_const_of_deriv_eq_zero hf hd 1 0
  let f : E → E := fun y => J y v
  change f (γ 1) = f (γ 0) at he
  rw [show γ 1 = x from one_smul ℝ x,show γ 0 = 0 from zero_smul ℝ x] at he
  exact he
end AncientKRF.Whole
end

/-! # Orthogonal complex structures have standard complex Euclidean coordinates -/
noncomputable section
open scoped ComplexConjugate
namespace AncientKRF.Whole
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 800000

theorem complex_norm (A : E →ₗ[ℝ] E) (hs : ∀ v, A (A v) = -v)
    (hi : ∀ x y, inner ℝ (A x) (A y) = inner ℝ x y) (z : ℂ) (x : E) :
    ‖z.re • x + z.im • A x‖ ≤ ‖z‖ * ‖x‖ := by
  have h : inner ℝ x (A x) = 0 := by
    have e := hi x (A x)
    rw [hs, inner_neg_right,real_inner_comm x (A x)] at e
    linarith
  have hn : ‖A x‖^2 = ‖x‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using hi x x
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, h, mul_pow, mul_pow, mul_pow, hn, Complex.sq_norm,
    Complex.normSq_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  exact le_of_eq (by ring)

/-- Real orthogonal identification intertwining multiplication by i and A.
In particular, the real dimension is even. -/
theorem complex_coordinates [FiniteDimensional ℝ E]
    (A : E →ₗ[ℝ] E) (hs : ∀ v, A (A v) = -v)
    (hi : ∀ x y, inner ℝ (A x) (A y) = inner ℝ x y) :
    ∃ m : ℕ, Module.finrank ℝ E = 2*m ∧
      ∃ L : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] E, ∀ v, L (Complex.I • v) = A (L v) := by
  have hA : (A : Module.End ℝ E) * A = -1 := by
    ext x
    exact hs x
  let φ := Complex.liftAux (A : Module.End ℝ E) hA
  let _ : Module ℂ E := Module.compHom E φ.toRingHom
  have act (z : ℂ) (x : E) : z • x = z.re • x + z.im • A x := by
    change (Complex.liftAux (A : Module.End ℝ E) hA z) x = _
    rw [Complex.liftAux_apply]
    rfl
  let _ : NormedSpace ℂ E := ⟨fun z x => (congrArg norm (act z x)).trans_le (complex_norm A hs hi z x)⟩
  let _ : IsScalarTower ℝ ℂ E := IsScalarTower.of_algebraMap_smul (fun r x => by
    rw [act]
    simp)
  let _ : FiniteDimensional ℂ E := Module.Finite.of_restrictScalars_finite ℝ ℂ E
  let B : E → E → ℂ := fun x y => ⟨inner ℝ x y,inner ℝ (A x) y⟩
  let _ : Inner ℂ E := ⟨B⟩
  have symm (x y : E) : conj (B y x) = B x y := by
    have a := hi y (A x)
    rw [hs,inner_neg_right,real_inner_comm (A x) y] at a
    exact Complex.ext (real_inner_comm _ _) a
  have add (x y z : E) : B (x+y) z = B x z + B y z := by
    apply Complex.ext <;> simp [B, inner_add_left]
  have scale (x y : E) (z : ℂ) : B (z • x) y = conj z * B x y := by
    rw [act]
    apply Complex.ext <;>
      simp [B, real_inner_smul_left,inner_add_left,inner_neg_left,hs]
  let _ : InnerProductSpace ℂ E :=
    ⟨fun x => (real_inner_self_eq_norm_sq x).symm,symm,add,scale⟩
  let m := Module.finrank ℂ E
  have dim : Module.finrank ℝ E = 2*m := by
    simpa [m, Complex.finrank_real_complex] using (Module.finrank_mul_finrank ℝ ℂ E).symm
  let U : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℂ] E := (stdOrthonormalBasis ℂ E).repr.symm
  let L : EuclideanSpace ℂ (Fin m) ≃ₗᵢ[ℝ] E :=
    ⟨U.toLinearEquiv.restrictScalars ℝ, U.norm_map⟩
  refine ⟨m,dim,L,fun v => ?_⟩
  change U (Complex.I • v) = A (U v)
  rw [map_smul, act]
  simp

end AncientKRF.Whole
end

/-! # The zero-dimensional factor -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
namespace AncientKRF.Whole

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [ConnectedSpace M]
  [IsManifold I ∞ M]

theorem point (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [ConnectedSpace M] (hn : Module.finrank ℝ E = 0) : Subsingleton M := by
  let _ : Subsingleton E := Module.finrank_zero_iff.mp hn
  let _ : DiscreteTopology M := by
    refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
    have eq : (extChartAt I x).source = {x} := by
      refine Set.eq_singleton_iff_unique_mem.mpr ⟨mem_extChartAt_source x,fun y hy => ?_⟩
      exact (extChartAt I x).injOn hy (mem_extChartAt_source x) (Subsingleton.elim _ _)
    rw [← eq, extChartAt_source]
    exact (chartAt H x).open_source
  exact subsingleton_of_preconnected_totallyDisconnected

theorem point_model (g : SmoothRiemannianMetric I M) (hn : Module.finrank ℝ E = 0) (p : M) :
    ∃ e : E ≃ₘ⟮𝓘(ℝ, E), I⟯ M, e 0 = p ∧
      pullbackMetricCross g e = euclideanMetric (E := E) := by
  let _ : Subsingleton E := Module.finrank_zero_iff.mp hn
  let _ : Subsingleton M := point I M hn
  let a : E ≃ M := ⟨fun _ => p,fun _ => 0,fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩
  let e : E ≃ₘ⟮𝓘(ℝ, E), I⟯ M := ⟨a,contMDiff_const,contMDiff_const⟩
  refine ⟨e,rfl,?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro z u v
  have h : u = 0 := Subsingleton.elim (α := E) u 0
  rw [h,map_zero,map_zero]

end AncientKRF.Whole
end

/-! # A complex Euclidean model with multiplication by i in the source -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF.Whole
open Descent
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

abbrev CSpace (m : ℕ) := EuclideanSpace ℂ (Fin m)

/-- This expresses the Cauchy–Riemann equations with respect to the fixed J. -/
def Intertwines {m : ℕ} (e : CSpace m ≃ₘ⟮𝓘(ℝ,CSpace m), I⟯ M) (J : TangentJ I M) : Prop :=
  ∀ z v : CSpace m, mfderiv 𝓘(ℝ,CSpace m) I e z (Complex.I • v) =
    J (e z) (mfderiv 𝓘(ℝ,CSpace m) I e z v)

omit [I.Boundaryless] [T2Space M] in
theorem standard (e : E ≃ₘ⟮𝓘(ℝ,E), I⟯ M)
    (he : pullbackMetricCross g e = euclideanMetric (E := E)) (hk : IsKahler g J) :
    ∃ m : ℕ, Module.finrank ℝ E = 2*m ∧
      ∃ f : CSpace m ≃ₘ⟮𝓘(ℝ,CSpace m), I⟯ M, f 0 = e 0 ∧
        pullbackMetricCross g f = euclideanMetric (E := CSpace m) ∧ Intertwines f J := by
  have h := kahler_cross e hk
  rw [he] at h
  let A : E →ₗ[ℝ] E := cross e J 0
  have hi (x y : E) : inner ℝ (A x) (A y) = inner ℝ x y := h.orthogonal 0 x y
  obtain ⟨m,hd,L,hL⟩ := complex_coordinates A (h.square 0) hi
  let a : CSpace m ≃ₘ[ℝ] E := L.toContinuousLinearEquiv.toDiffeomorph
  let f := a.trans e
  have df (z v : CSpace m) : mfderiv 𝓘(ℝ,CSpace m) I f z v =
      mfderiv 𝓘(ℝ,E) I e (a z) (L v) := by
    have d : mfderiv 𝓘(ℝ,CSpace m) 𝓘(ℝ,E) a z v = L v := by
      rw [mfderiv_eq_fderiv]
      change (fderiv ℝ (⇑L.toContinuousLinearEquiv) z) v = L v
      rw [L.toContinuousLinearEquiv.hasFDerivAt.fderiv]
      rfl
    have c : mfderiv 𝓘(ℝ,CSpace m) I f z =
        (mfderiv 𝓘(ℝ,E) I e (a z)).comp (mfderiv 𝓘(ℝ,CSpace m) 𝓘(ℝ,E) a z) :=
      mfderiv_comp z (e.mdifferentiable (by simp) _) (a.mdifferentiable (by simp) _)
    exact (DFunLike.congr_fun c v).trans (congrArg (mfderiv 𝓘(ℝ,E) I e (a z)) d)
  refine ⟨m,hd,f,congrArg e (L.map_zero),?_,?_⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro z v w
    have hm (x y : E) : g.inner (e (a z)) (mfderiv 𝓘(ℝ,E) I e (a z) x)
        (mfderiv 𝓘(ℝ,E) I e (a z) y) = inner ℝ x y := by
      erw [← pullbackMetricCross_inner g e (a z) x y,he]
      rfl
    rw [pullbackMetricCross_inner]
    exact (congrArg₂ (fun u r => g.inner (f z) u r) (df z v) (df z w)).trans
      ((hm (L v) (L w)).trans (L.inner_map_map v w))
  · intro z v
    have hl : L (Complex.I • v) = cross e J (a z) (L v) :=
      (hL v).trans (constant_structure h (a z) (L v)).symm
    exact (df z _).trans ((congrArg (mfderiv 𝓘(ℝ,E) I e (a z)) hl).trans
      ((cross_apply e J (a z) (L v)).trans (congrArg (J (f z)) (df z v).symm)))

end AncientKRF.Whole
end

/-! # The flat branch of Theorem 3.3 on the original manifold -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
namespace AncientKRF

open Whole
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow I M} {J : TangentJ I M} {κ : ℝ}

/-- A single map on the original manifold identifies every metric with the
standard Euclidean one and intertwines the fixed complex structures. -/
def ComplexEuclidean (F : AncientFlow I M) (J : TangentJ I M) (p : M) : Prop :=
  ∃ m : ℕ, Module.finrank ℝ E = 2*m ∧
    ∃ e : CSpace m ≃ₘ⟮𝓘(ℝ,CSpace m), I⟯ M, e 0 = p ∧ Intertwines e J ∧
      ∀ t ≤ 0, pullbackMetricCross (F.S.metric t) e = euclideanMetric (E := CSpace m)

theorem AncientFlow.KappaSolution.flat_model (h : F.KappaSolution J κ)
    (hz : ∀ t ≤ 0, ∀ x, F.S.scalar t x = 0) (p : M) : ComplexEuclidean F J p := by
  have model : ∃ e : E ≃ₘ⟮𝓘(ℝ,E), I⟯ M, e 0 = p ∧
      pullbackMetricCross (F.S.metric 0) e = euclideanMetric (E := E) := by
    by_cases hd : Module.finrank ℝ E = 0
    · exact point_model (F.S.metric 0) hd p
    let _ : NeZero (Module.finrank ℝ E) := ⟨hd⟩
    let _ : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
    let _ : T2Space (TangentBundle I M) := inferInstance
    exact euclidean_model (F.complete 0 le_rfl) (h.nc 0 le_rfl) (h.kahler 0 le_rfl)
      (h.bk 0 le_rfl) (hz 0 le_rfl) p
  obtain ⟨e,he,hm⟩ := model
  obtain ⟨m,dim,f,hf,hg,hj⟩ := standard e hm (h.kahler 0 le_rfl)
  refine ⟨m,dim,f,hf.trans he,hj,fun t ht => ?_⟩
  rw [h.static hz ht]
  exact hg

/-- The alternative supplies a genuine nonzero curvature tensor at
a spacetime point, as needed before translating and dilating. -/
theorem AncientFlow.KappaSolution.flat_or_positive (h : F.KappaSolution J κ) :
    (∀ p, ComplexEuclidean F J p) ∨
      ∃ t ≤ 0, ∃ x, 0 < F.S.scalar t x ∧ metricRm04At (F.S.metric t) x ≠ 0 := by
  by_cases hz : ∀ t ≤ 0, ∀ x, F.S.scalar t x = 0
  · exact Or.inl (h.flat_model hz)
  push Not at hz
  obtain ⟨t,ht,x,hn⟩ := hz
  exact Or.inr ⟨t,ht,x,lt_of_le_of_ne (h.curvature ht x).1 hn.symm,
    fun r => hn (metricScalarAt_eq_zero_of_metricRm04At_eq_zero _ _ r)⟩

end AncientKRF
end
