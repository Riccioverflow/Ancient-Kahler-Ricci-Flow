import KRFRank.SquareFlat
import KRFRank.Reaction

/-! # A null diagonal entry with zero rough Laplacian kills the first derivatives -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.TwoPlanes
open Sectional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1800000


open TensorNabla.Iterated TensorNabla.Regularity
open HomBundle.General
variable {s : ℕ}

local notation "VF" => ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _)
local notation "TF" => Field.Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)



open Filter
open scoped Topology

omit [CompleteSpace E] in
theorem derivative_zero (g : SmoothRiemannianMetric I M) (T : TF s)
    (V : Fin s → VF) (p : M) (hV : ∀ i, metricCov g (V i) p = 0)
    (hn : ∀ i (w : TangentSpace I p), T p (Function.update (fun j => V j p) i w) = 0)
    (h₀ : T p (fun i => V i p) = 0) (hf : ∀ y, T y (fun i => V i y) ≤ 0)
    (hr : roughLap0SField g T p (fun i => V i p) = 0)
    {l : M → ℝ} (hl : ContMDiff I 𝓘(ℝ,ℝ) ∞ l) (hl₀ : l p = 0)
    {C : ℝ} (hb : ∀ᶠ y in 𝓝 p, C * T y (fun i => V i y) + (l y)^2 ≤ 0)
    (w : TangentSpace I p) : mvfderiv (I := I) l p w = 0 := by
  let f := fun y => T y (fun i => V i y)
  have hm : IsLocalMax f p := Eventually.of_forall fun y => (hf y).trans_eq h₀.symm
  have hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ f := tensor0SField_eval_smooth_slots_contMDiffAt T V
  unfold roughLap0SField covDiv0SField at hr
  rw [metricTraceFirstTwoField_apply_orthonormal_basis g _ (frame g p)] at hr
  have he := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ =>
    normal_maximum g T V p hV hn hm (smoothOrthoFrameBasis g p i))).mp hr
  have hd : (mvfderiv (I := I) l p).toLinearMap = 0 := by
    apply (smoothOrthoFrameBasis g p).ext
    intro i
    obtain ⟨X,hp,hX⟩ := exists_section_with_value_and_covariantDerivative_zero
      (metricCov g) p (smoothOrthoFrameBasis g p i)
    change mvfderiv (I := I) l p (smoothOrthoFrameBasis g p i) = 0
    rw [← hp]
    apply square_flat g X p hX hs hl h₀ hl₀ _ hb
    have he' := he i (Finset.mem_univ i)
    rw [← hp] at he'
    have eq : metricTraceInput (I := I) (X p) (X p) (fun i => V i p) =
        Fin.cons (X p) (Fin.cons (X p) (fun i => V i p)) := by
      funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ k => cases k using Fin.cases <;> rfl
    rw [eq,← second_derivative g T V X p hV hX hn] at he'
    exact he'
  exact DFunLike.congr_fun hd w

end AncientKRF.TwoPlanes
end
