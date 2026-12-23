import FullKRF.RotateAlong

/-! # The complex structure is parallel also on vector fields along maps -/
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

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}
namespace FormPower

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  {f : Y → M}
  {v w : ∀ z, TangentSpace (𝓡 n) (f z)}
omit [SigmaCompactSpace M]

variable {p : Y}
attribute [local instance] localTwo localOne


omit [T2Space M] in
theorem along_section (hf : ContMDiff I (𝓡 n) ∞ f) (X : SmoothField (𝓡 n) M) :
    Along (n := n) I f (fun z => X (f z)) :=
  X.contMDiff.comp hf

theorem Along.deriv_rotate (hv : Along (n := n) I f v) (k : IsKahler G J)
    (hf : ContMDiff I (𝓡 n) ∞ f) (a : TangentSpace I p) :
    alongD G I f (fun z => J (f z) (v z)) p a = J (f p) (alongD G I f v p a) := by
  apply metric_test G
  intro u
  obtain ⟨U,hU⟩ := ContMDiffSection.exists_eq_at (I := 𝓡 n)
    (F := EuclideanSpace ℝ (Fin n)) (V := (TangentSpace (𝓡 n) : M → Type _))
    (n := (⊤ : ℕ∞)) (f p) u
  rw [← hU]
  let W : SmoothField (𝓡 n) M := ⟨fun x => J x (U x),k.smooth U U.contMDiff⟩
  have ha := (hv.rotate k hf).deriv_inner (along_section hf U) G a
  have hb := hv.deriv_inner (along_section hf W) G a
  have he : (fun z => G.inner (f z) (J (f z) (v z)) (U (f z))) =
      -(fun z => G.inner (f z) (v z) (W (f z))) :=
    funext fun z => Harnack.kahler_skew k _ _ _
  rw [he,mvfderiv_neg,neg_apply,hb,alongD_section G hf W,alongD_section G hf U] at ha
  have hw : leviCivitaConnection G W (f p) (mfderiv I (𝓡 n) f p a) =
      J (f p) (leviCivitaConnection G U (f p) (mfderiv I (𝓡 n) f p a)) :=
    k.parallel U U.contMDiff _ _
  rw [hw,Harnack.kahler_skew k,show W (f p) = J (f p) (U (f p)) from rfl] at ha
  rw [Harnack.kahler_skew k]
  linarith only [ha]

theorem Along.deriv_form (hv : Along (n := n) I f v) (hw : Along (n := n) I f w)
    (k : IsKahler G J) (hf : ContMDiff I (𝓡 n) ∞ f) (a : TangentSpace I p) :
    mvfderiv I (fun z => form G J (f z) (v z) (w z)) p a =
      form G J (f p) (alongD G I f v p a) (w p) +
      form G J (f p) (v p) (alongD G I f w p a) := by
  simp only [form_apply,(hv.rotate k hf).deriv_inner hw G a,hv.deriv_rotate k hf]

end FormPower

end Paper
end AncientKRF
end
