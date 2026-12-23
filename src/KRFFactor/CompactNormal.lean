import KRFFactor.NormalBochner
import KRFSplitting.RicciNull

/-! # Gradients with zero Levi form along a compact complex slice -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.DifferentialForm (ofCotangent exteriorDerivative exteriorDerivative_ofCotangent_apply)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates

namespace AncientKRF.Factor
set_option maxHeartbeats 1550000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] {g : SmoothRiemannianMetric I M}
  {J : TangentJ I M}

open Sphere
variable [I.Boundaryless] {f : M → ℝ}
open DifferentialGeometry.DifferentialForm (pullback exteriorDerivative_pullback pullback_apply)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {N : Type*} [TopologicalSpace N] [ChartedSpace D N] [IsManifold 𝓘(ℝ,D) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [CompactSpace N]
  {a : SmoothRiemannianMetric 𝓘(ℝ,D) N} {A : TangentJ 𝓘(ℝ,D) N}
  {ι : N → M}
local notation "I₂" => 𝓘(ℝ,D)

theorem compact_normal (hk : IsKahler g J) (hb : ∀ y, BKAt g J y)
    (ha : IsKahler a A) (hi : ContMDiff I₂ I ∞ ι)
    (hc : ∀ x v, mfderiv I₂ I ι x (A x v) = J (ι x) (mfderiv I₂ I ι x v))
    (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f)
    (hz : ∀ x v w, levi g J f (ι x) (mfderiv I₂ I ι x v) w = 0)
    (x : N) (v : TangentSpace I₂ x) :
    let w := mfderiv I₂ I ι x v
    bisec (paperRm g (ι x)) (J (ι x)) w (gradFun g f (ι x)) = 0 ∧
      (leviCivitaConnection g).toFun (gradFun g f) (ι x) w = 0 := by
  obtain ⟨α,hα⟩ := normal_bochner hk hf
  let β := pullback ι hi α
  let H (y : N) := mfderiv I₂ I ι y
  let Y := gradFun g f
  let L (y : N) := (leviCivitaConnection g).toFun Y (ι y)
  have he (y : N) (u : TangentSpace I₂ y) : exteriorDerivative β y ![u,A y u] =
      bisec (paperRm g (ι y)) (J (ι y)) (H y u) (Y (ι y)) +
        2 * g.inner (ι y) (L y (H y u)) (L y (H y u)) := by
    unfold β
    rw [← exteriorDerivative_pullback,pullback_apply]
    change exteriorDerivative α (ι y) (fun i => mfderiv I₂ I ι y (![u,A y u] i)) = _
    rw [show (fun i => mfderiv I₂ I ι y (![u,A y u] i)) =
      ![mfderiv I₂ I ι y u,mfderiv I₂ I ι y (A y u)] by funext i; fin_cases i <;> rfl,hc]
    exact hα _ _ (hz y u)
  have hn (y : N) := (complexBK_iff (hk.identities (ι y))).mp (hb (ι y))
  have hp (y : N) (u : TangentSpace I₂ y) : 0 ≤ exteriorDerivative β y ![u,A y u] := by
    rw [he]
    refine add_nonneg (hn _ _ _) (mul_nonneg (by norm_num) ?_)
    by_cases h : L y (H y u) = 0
    · rw [h,map_zero]
    exact (g.pos _ _ h).le
  let b := smoothOrthoFrameBasis a x
  have hz' (i : Fin (Module.finrank ℝ D)) :
      bisec (paperRm g (ι x)) (J (ι x)) (H x (b i)) (Y (ι x)) = 0 ∧
        L x (H x (b i)) = 0 := by
    have hu : exteriorDerivative β x ![b i,A x (b i)] = 0 := exact_trace_zero ha β hp x i
    rw [he] at hu
    have h : L x (H x (b i)) = 0 := by
      by_contra hne
      linarith only [hu,hn x (H x (b i)) (Y (ι x)),g.pos (ι x) _ hne]
    rw [h,map_zero,mul_zero,add_zero] at hu
    exact ⟨hu,h⟩
  have ht := hk.identities (ι x)
  let R : TangentSpace I₂ x →ₗ[ℝ] ℝ := {
    toFun := fun w => paperRm g (ι x) (H x w) (J (ι x) (H x v)) (Y (ι x)) (J (ι x) (Y (ι x)))
    map_add' := by intro u w; rw [map_add,ht.add]
    map_smul' := by intro r u; rw [map_smul,paperRm_smul]; rfl }
  have hr : R = 0 := b.ext (fun i =>
    ht.bisec_null (paperRm_smul g _) (hn x) (hz' i).1 (H x v))
  have hl : (L x).toLinearMap.comp (H x).toLinearMap = 0 := b.ext fun i => (hz' i).2
  exact ⟨DFunLike.congr_fun hr v,DFunLike.congr_fun hl v⟩

end AncientKRF.Factor
end
