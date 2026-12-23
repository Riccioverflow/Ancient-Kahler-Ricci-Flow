import KRFFactor.Slice
import KRFDescent.Solution

/-! # Restriction of a parallel product complex structure to each factor -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
namespace AncientKRF.Factor
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E F H K M X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
   [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
   [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  [TopologicalSpace X] [ChartedSpace K X] [IsManifold J ∞ X] [T2Space X]
  {g : SmoothRiemannianMetric I M} {h : SmoothRiemannianMetric J X}
  {A : TangentJ I M} {B : TangentJ J X}
  {U : TangentJ (I.prod J) (M × X)}

theorem kahler_left (k : IsKahler (g.prod h) U)
    (hu : ∀ x v, U x v = (A x.1 v.1,B x.2 v.2)) (q : X) : IsKahler g A := by
  let Z : SmoothField J X := 0
  have hs (Y : SmoothField I M) :
      ContMDiff I (I.prod 𝓘(ℝ,E)) ∞ (T% fun x => A x (Y x)) := by
    let L := productVectorField Y Z
    have ht := k.smooth L L.contMDiff
    have hp : ContMDiff (I.prod J) I ∞ (@Prod.fst M X) := contMDiff_fst
    have hi : ContMDiff I (I.prod J) ∞ (fun x : M => (x,q)) :=
      contMDiff_id.prodMk contMDiff_const
    have hc := (hp.contMDiff_tangentMap (m := ∞) (by simp)).comp (ht.comp hi)
    convert hc using 1
    funext x
    simp only [Function.comp_apply,tangentMap_prodFst,hu]
    rfl
  refine ⟨?_,?_,fun Y hY => hs ⟨Y,hY⟩,?_⟩
  · intro x v
    have hv := k.square (x,q) (v,0)
    rw [hu,hu] at hv
    exact congrArg (fun w => w.1) hv
  · intro x v w
    have hv := k.orthogonal (x,q) (v,0) (w,0)
    rw [hu,hu,SmoothRiemannianMetric.prod_inner,SmoothRiemannianMetric.prod_inner] at hv
    simpa only [map_zero,zero_add,add_zero] using hv
  · intro Y hY x v
    let V : SmoothField I M := ⟨Y,hY⟩
    let R : SmoothField I M := ⟨fun x => A x (Y x),hs V⟩
    let L := productVectorField V Z
    have he : (fun z => U z (L z)) =
        (⇑(productVectorField R Z)) := by
      funext z
      rw [hu]
      change (A z.1 (Y z.1),B z.2 0) = _
      rw [map_zero]
      rfl
    have hv := k.parallel L L.contMDiff (x,q) (v,0)
    rw [he,hu] at hv
    unfold L at hv
    rw [leviCivita_productVectorField_apply,leviCivita_productVectorField_apply] at hv
    exact congrArg (fun w => w.1) hv


theorem kahler_right (k : IsKahler (g.prod h) U)
    (hu : ∀ x v, U x v = (A x.1 v.1,B x.2 v.2)) (q : M) : IsKahler h B := by
  let Z : SmoothField I M := 0
  have hs (Y : SmoothField J X) :
      ContMDiff J (J.prod 𝓘(ℝ,F)) ∞ (T% fun x => B x (Y x)) := by
    let L := productVectorField Z Y
    have ht := k.smooth L L.contMDiff
    have hp : ContMDiff (I.prod J) J ∞ (@Prod.snd M X) := contMDiff_snd
    have hi : ContMDiff J (I.prod J) ∞ (fun x : X => (q,x)) :=
      contMDiff_const.prodMk contMDiff_id
    have hc := (hp.contMDiff_tangentMap (m := ∞) (by simp)).comp (ht.comp hi)
    convert hc using 1
    funext x
    simp only [Function.comp_apply,tangentMap_prodSnd,hu]
    rfl
  refine ⟨?_,?_,fun Y hY => hs ⟨Y,hY⟩,?_⟩
  · intro x v
    have hv := k.square (q,x) (0,v)
    rw [hu,hu] at hv
    exact congrArg (fun w => w.2) hv
  · intro x v w
    have hv := k.orthogonal (q,x) (0,v) (0,w)
    rw [hu,hu,SmoothRiemannianMetric.prod_inner,SmoothRiemannianMetric.prod_inner] at hv
    simpa only [map_zero,zero_add,add_zero] using hv
  · intro Y hY x v
    let V : SmoothField J X := ⟨Y,hY⟩
    let R : SmoothField J X := ⟨fun x => B x (Y x),hs V⟩
    let L := productVectorField Z V
    have he : (fun z => U z (L z)) =
        (⇑(productVectorField Z R)) := by
      funext z
      rw [hu]
      change (A z.1 0,B z.2 (Y z.2)) = _
      rw [map_zero]
      rfl
    have hv := k.parallel L L.contMDiff (q,x) (0,v)
    rw [he,hu] at hv
    unfold L at hv
    rw [leviCivita_productVectorField_apply,leviCivita_productVectorField_apply] at hv
    exact congrArg (fun w => w.2) hv


end AncientKRF.Factor
end
