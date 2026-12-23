import KRFRank.GradientAlong
import KRFRank.RadialEquation

/-! # Differentiating a curvature contraction with a vanishing gradient slot -/
noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.TensorInner

open DifferentialGeometry.Geometry.TensorField.Coordinates
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open TwoPlanes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}
variable {U V : ∀ s, TangentSpace I (γ s)} {t : ℝ} {A : M ≃ₘ⟮I,I⟯ M}

open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Geodesic.Equation
variable {b : ℝ}

variable {f : C^∞⟮I,M;ℝ⟯}

local notation "D" => velocity (I := I) γ
variable {a : ℝ}
local notation "G" => (fun s => gradFun g f (γ s))

open DifferentialGeometry.Geometry.TensorField

omit [BoundarylessManifold I M] [CompleteSpace E] in
theorem tensor_zero_slot {k : ℕ} (A : Tensor0SField (I := I) (M := M) (n := ∞) k)
    (hc : ContMDiff Iᵣ I ∞ γ) (Y : Fin k → ∀ s, TangentSpace I (γ s))
    (hy : ∀ i, DifferentiableAt ℝ (chartRepAt (I := I) γ (Y i) 0) 0)
    (j : Fin k) (hz : Y j 0 = 0) :
    HasDerivAt (fun t => A (γ t) (fun i => Y i t))
      (A (γ 0) (Function.update (fun i => Y i 0) j (covDerivAlong (I := I) g γ (Y j) 0))) 0 := by
  have h := tensor_eval_deriv g A γ Y 0 (hc.mdifferentiable (by simp) _) hy
  have he : metricNabla0S g A (γ 0) (Fin.cons (D 0) (fun i => Y i 0)) = 0 :=
    (metricNabla0S g A (γ 0)).map_coord_zero j.succ (by rw [Fin.cons_succ]; exact hz)
  rw [metricNabla0S_apply] at he
  erw [he] at h
  rw [zero_add,Finset.sum_eq_single j] at h
  · exact h
  · intro i _ hij
    exact (A (γ 0)).map_coord_zero j (by rw [Function.update_of_ne hij.symm]; exact hz)
  · simp

theorem Weight.curvature_slot (hv : Weight g (γ 0) (D 0) a) (hk : IsKahler g J)
    (hs : gradientRicciSoliton g f 1) (hc : ContMDiff Iᵣ I ∞ γ) (hg : IsGeodesic g γ)
    (hp : gradFun g f (γ 0) = 0) (hu : Stationary g γ U 0) :
    HasDerivAt (fun t => metricRm04 g (γ t) (vec4 (U t) (D t) (G t) (U t)))
      (a * paperRm g (γ 0) (U 0) (D 0) (U 0) (D 0)) 0 := by
  let Y : Fin 4 → ∀ t, TangentSpace I (γ t) := ![U,D,G,U]
  have hy (i) : DifferentiableAt ℝ (chartRepAt (I := I) γ (Y i) 0) 0 := by
    fin_cases i
    · exact hu.1
    · exact (velocity_stationary hc hg 0).1
    · exact grad_along_diff g f hc 0
    exact hu.1
  have h := tensor_zero_slot (g := g) (metricRm04 g) hc Y hy 2 hp
  have hd : covDerivAlong (I := I) g γ (Y 2) 0 = a • D 0 := hv.grad_along hk hs hc
  have he (t : ℝ) : (fun i => Y i t) = vec4 (I := I) (U t) (D t) (G t) (U t) := by
    funext i; fin_cases i <;> rfl
  have he' : Function.update (fun i => Y i 0) 2 (a • D 0) =
      vec4 (I := I) (U 0) (D 0) (a • D 0) (U 0) := by
    funext i; fin_cases i <;> rfl
  rw [hd,he'] at h
  simp only [he] at h
  have h₁ := hk.identities (γ 0)
  have h₂ : metricRm04 g (γ 0) (vec4 (U 0) (D 0) (a • D 0) (U 0)) =
      -paperRm g (γ 0) (U 0) (D 0) (a • D 0) (U 0) := by rw [paperRm,neg_neg]; rfl
  rw [h₂,h₁.pair,paperRm_smul,h₁.skew (D 0) (U 0),mul_neg,neg_neg] at h
  exact h

end AncientKRF.Soliton
end
