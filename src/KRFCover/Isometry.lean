import KRFCover.Split
import Mathlib.Tactic
import DifferentialGeometry.Geometry.Metric.Euclidean.Curvature
import DifferentialGeometry.Geometry.Metric.Pullback.Product
import DifferentialGeometry.Geometry.Curvature.Product
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciNaturalityCross

/-! # Product isometries preserve the flat and positive Ricci factors -/

noncomputable section
open Bundle Manifold Set Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph

namespace AncientKRF.Cover
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]


variable {Φ : (M × V) ≃ₘ⟮(I.prod 𝓘(ℝ,V)),(I.prod 𝓘(ℝ,V))⟯ (M × V)}

private theorem vertical (hr : ∀ x (u : TangentSpace I x), u ≠ 0 → 0 < ricciTensor g x u u)
    (hi : pullbackMetricCross (g.prod (euclideanMetric (E := V))) Φ = g.prod (euclideanMetric (E := V)))
    (x : M × V) (w : V) :
    (mfderiv (I.prod 𝓘(ℝ,V)) (I.prod 𝓘(ℝ,V)) Φ x (0,w)).1 = 0 := by
  let z : TangentSpace (I.prod 𝓘(ℝ,V)) x := (0,w)
  have he := ricciTensor_pullbackCross (g.prod (euclideanMetric (E := V))) Φ x z z
  rw [hi,ricciTensor_productMetric,ricciTensor_productMetric,
    euclideanMetric_ricciTensor,euclideanMetric_ricciTensor] at he
  simp only [z,map_zero,add_zero] at he
  by_contra hn
  exact (hr (Φ x).1 _ hn).ne he

omit [I.Boundaryless] in
private theorem horizontal
    (hi : pullbackMetricCross (g.prod (euclideanMetric (E := V))) Φ = g.prod (euclideanMetric (E := V)))
    (x : M × V) (hv : ∀ w : V, (mfderiv (I.prod 𝓘(ℝ,V)) (I.prod 𝓘(ℝ,V)) Φ x (0,w)).1 = 0)
    (v : TangentSpace I x.1) :
    (mfderiv (I.prod 𝓘(ℝ,V)) (I.prod 𝓘(ℝ,V)) Φ x (v,0)).2 = 0 := by
  let D := mfderiv (I.prod 𝓘(ℝ,V)) (I.prod 𝓘(ℝ,V)) Φ x
  let B : V →ₗ[ℝ] V := (LinearMap.snd ℝ E V).comp
    (D.toLinearMap.comp (LinearMap.inr ℝ E V))
  have hinj : Injective B := by
    intro a b hab
    have hed : D (0,a) = D (0,b) := Prod.ext ((hv a).trans (hv b).symm) hab
    have hiD : Injective D := (Φ.mfderivToContinuousLinearEquiv (by decide) x).injective
    exact congrArg Prod.snd (hiD hed)
  obtain ⟨w,hw⟩ := (LinearMap.surjective_of_injective hinj) (D (v,0)).2
  have he := congrArg (fun k : SmoothRiemannianMetric (I.prod 𝓘(ℝ,V)) (M × V) =>
    k.inner x (show TangentSpace (I.prod 𝓘(ℝ,V)) x from (v,0))
      (show TangentSpace (I.prod 𝓘(ℝ,V)) x from (0,w))) hi
  rw [pullbackMetricCross_inner,SmoothRiemannianMetric.prod_inner,
    SmoothRiemannianMetric.prod_inner,hv w] at he
  change g.inner (Φ x).1 (D (v,0)).1 0 + (euclideanMetric (E := V)).inner (Φ x).2 (D (v,0)).2 (B w) =
    g.inner x.1 v 0 + (euclideanMetric (E := V)).inner x.2 0 w at he
  rw [hw] at he
  simp only [map_zero,zero_apply,zero_add] at he
  by_contra hn
  exact ((euclideanMetric (E := V)).pos (Φ x).2 _ hn).ne' he

/-- The second component can have any dimension, including zero. -/
theorem split_isometry [ConnectedSpace M]
    (hr : ∀ x (u : TangentSpace I x), u ≠ 0 → 0 < ricciTensor g x u u)
    (hi : pullbackMetricCross (g.prod (euclideanMetric (E := V))) Φ = g.prod (euclideanMetric (E := V))) :
    ∃ (φ : M ≃ₘ⟮I,I⟯ M) (ψ : V ≃ₘ[ℝ] V),
      Φ = φ.prodCongr ψ ∧ pullbackMetricCross g φ = g ∧ pullbackMetricCross (euclideanMetric (E := V)) ψ = (euclideanMetric (E := V)) := by
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (n := ∞) (by decide)
  let p := Classical.arbitrary M
  obtain ⟨φ,ψ,hs⟩ := Split.exists_prod_diffeomorph_of_mfderiv_off_diagonal_zero Φ
    (vertical hr hi) (fun x => horizontal hi x (vertical hr hi x)) p
  have hΦ : Φ = φ.prodCongr ψ := Diffeomorph.ext fun x => hs x.1 x.2
  rw [hΦ,Metric.Pullback.Diffeomorph.pullbackMetricCross_prodCongr] at hi
  refine ⟨φ,ψ,hΦ,?_,?_⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro y v w
    have he := congrArg (fun k : SmoothRiemannianMetric (I.prod 𝓘(ℝ,V)) (M × V) =>
      k.inner (y,0) (show TangentSpace (I.prod 𝓘(ℝ,V)) (y,0) from (v,0))
        (show TangentSpace (I.prod 𝓘(ℝ,V)) (y,0) from (w,0))) hi
    simpa only [SmoothRiemannianMetric.prod_inner,map_zero,add_zero] using he
  · apply SmoothRiemannianMetric.ext_inner
    intro y v w
    have he := congrArg (fun k : SmoothRiemannianMetric (I.prod 𝓘(ℝ,V)) (M × V) =>
      k.inner (p,y) (show TangentSpace (I.prod 𝓘(ℝ,V)) (p,y) from (0,v))
        (show TangentSpace (I.prod 𝓘(ℝ,V)) (p,y) from (0,w))) hi
    simpa only [SmoothRiemannianMetric.prod_inner,map_zero,zero_add] using he

end AncientKRF.Cover
end
