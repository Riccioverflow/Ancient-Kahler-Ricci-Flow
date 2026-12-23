import FullKRF.RealRicci
import KRFWhole.Flat

/-! # The flat metric in arbitrary real dimension
Adapted from KRFWhole.Flat using vanishing of the full real curvature tensor. -/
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
namespace Paper.FlatModel
open Radius DifferentialGeometry.Geometry.Metric.TensorInner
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
    (hn : SliceNoncollapsed g κ) (hz : ∀ x, metricRm04At g x = 0) (p : M) :
    Comparison.InjectivityRadius.intrinsicInjRadius g hE p = ⊤ := by
  by_contra hfin
  let r := Comparison.InjectivityRadius.intrinsicInjRadius g hE p
  let D := r.toReal + 1
  have hd : 0 < D := by unfold D; positivity
  obtain ⟨s,hs,ratio⟩ := Radius.scale E hd hn.1
  obtain ⟨K,hk,hpi,he⟩ := Radius.curvature_scale N (show 0 < 8*s by linarith)
  have hrm : ∀ y, riemannianEDist I p y < ENNReal.ofReal (8*s) → rmNorm g y ≤ K := by
    intro y _
    have hh := (Metric.TensorInner.FiberMetric.normSq0S_eq_zero_iff g y 4 _).mpr (hz y)
    rw [rmNorm,hh,Real.sqrt_zero]
    exact hk.le
  have ric : BonnetMyers.RicciBoundedBelow g (-(((N - 1 : ℕ) : ℝ) * (0:ℝ)^2)) := by
    intro y v
    let e := smoothOrthoFrameBasis g y
    have he (i j : Fin N) : g.inner y (e i) (e j) = if i = j then 1 else 0 := by
      simp only [e,smoothOrthoFrameBasis_apply]
      exact smoothOrthoFrame_orthonormal_at_center g y i j
    have ht : metricRicciAt g y (vec2 v v) = 0 := by
      rw [← sectional_trace g y v e he]
      apply Finset.sum_eq_zero
      intro i _
      rw [paperRm,metricRm04StandardAt,hz,tensor04StandardAt]
      exact neg_zero
    rw [metricRicciAt_apply_eq_ricciTensor] at ht
    simp [ht]
  have vol := hn.2 p s (hd.trans hs) (fun y _ => by rw [metricScalarAt_eq_zero_of_metricRm04At_eq_zero g y (hz y)]; positivity)
  simp only [riemannianBallOf, riemannianEDistOf_eq_riemannianEDist g hE] at vol
  have inj := intrInj_ge_vol_of_ball g hE p (ρ:=8*s) (R:=8*s) (r₀:=s) (s:=s) (q:=0)
    hk (by linarith) le_rfl hpi hrm he (by linarith) (by linarith) (by linarith)
    (by linarith) le_rfl ric vol
  have hlt : ENNReal.ofReal D < r := lt_of_lt_of_le ratio inj
  have gt := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin).mpr hlt
  rw [ENNReal.toReal_ofReal hd.le] at gt
  exact (lt_irrefl r.toReal) (lt_trans (lt_add_one _) gt)

theorem injective (hE : IsMetricNorm (I := I) g)
    (hn : SliceNoncollapsed g κ) (hz : ∀ x, metricRm04At g x = 0) (p : M) :
    Function.Injective (intrinsicFramedExp g hE p) := by
  intro u v huv
  let D := max ‖u‖ ‖v‖ + 1
  have hi : ENNReal.ofReal D < Comparison.InjectivityRadius.intrinsicInjRadius g hE p := by
    rw [infinite_radius hE hn hz p]
    exact ENNReal.ofReal_lt_top
  apply Comparison.InjectivityRadius.intrinsicInjOn_ball g hE p hi _ _ huv
  · simpa [D] using (lt_add_of_le_of_pos (le_max_left ‖u‖ ‖v‖) zero_lt_one)
  · simpa [D] using (lt_add_of_le_of_pos (le_max_right ‖u‖ ‖v‖) zero_lt_one)

end Paper.FlatModel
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
namespace Paper.FlatModel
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
theorem curvature_zero (hz : ∀ x, metricRm04At g x = 0) (p : M) (u v w : TangentSpace I p) :
    riemannOp (leviCivitaConnection g) p u v w = 0 := by
  have ht := hz p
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
    (hz : ∀ x, metricRm04At g x = 0) (p : M) :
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
      (curvature_zero hz) p
  have hinj : Function.Injective f := by
    intro u v
    obtain ⟨a,rfl⟩ := (intrinsicFrameCLE g p).surjective u
    obtain ⟨b,rfl⟩ := (intrinsicFrameCLE g p).surjective v
    intro heq
    exact congrArg (intrinsicFrameCLE g p) (injective hE hn hz p heq)
  refine ⟨hlocal.diffeomorphOfBijective ⟨hinj,hsurj⟩, expMapIntrinsic_zero g hE p, ?_⟩
  intro u v w
  exact (hisom u v w).trans (hE.inner_eq p v w)

end Paper.FlatModel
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

theorem Paper.FlatModel.ricci_zero (hz : ∀ x, metricRm04At g x = 0) (p : M) (u v : TangentSpace I p) :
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
  rw [Paper.FlatModel.curvature_zero hz, map_zero]
  rfl

variable [SigmaCompactSpace M] {F : AncientFlow I M}

theorem Paper.FlatModel.static
    (hz : ∀ t ≤ 0, ∀ x, metricRm04At (F.S.metric t) x = 0) {t : ℝ} (ht : t ≤ 0) :
    F.S.metric t = F.S.metric 0 := by
  apply SmoothRiemannianMetric.ext_inner
  intro x u v
  let f := fun s => (F.S.metric s).inner x u v
  have hd (s : ℝ) (hs : s ∈ Iic (0:ℝ)) : HasDerivWithinAt f 0 (Iic 0) s := by
    have e := F.equation s hs x u v
    rw [Paper.FlatModel.ricci_zero (hz s hs),mul_zero] at e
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
namespace Paper.FlatModel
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
    (hz : ∀ x, metricRm04At g x = 0) (p : M) :
    ∃ e : E ≃ₘ⟮𝓘(ℝ, E), I⟯ M, e 0 = p ∧
      pullbackMetricCross g e = euclideanMetric (E := E) := by
  obtain ⟨e,he,hm⟩ := tangent_model hg hn hz p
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

end Paper.FlatModel
end AncientKRF
end
