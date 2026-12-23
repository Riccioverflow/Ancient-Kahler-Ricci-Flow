import KRFRank.SolitonExtremum
import KRFRank.NormalSlots

/-! # Differentiating the soliton formula in normal extensions at a critical point -/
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
open KahlerIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1400000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
open TensorNabla TensorNabla.Regularity
open Set Filter
open scoped Topology

local notation "Rk" => Module.finrank ℝ E
variable {e : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x)}
    {c l : ℝ}

local notation "TM" => TangentBundle I M
local notation "B₂" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
local notation "Fn" => C^∞⟮I,M;ℝ⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2}
    {S : Set (TangentBundle I M)} {m : ℝ}


variable {f : C^∞⟮I,M;ℝ⟯} {σ : ℝ}


open TensorNabla.Iterated
open HomBundle.General

local notation "VF" => SmoothField I M
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)

omit [I.Boundaryless] [CompleteSpace E] [BoundarylessManifold I M] in
theorem derivative_zero_slot {s : ℕ} (g : SmoothRiemannianMetric I M) (A : TF s)
    (V : Fin s → VF) (X : VF) (p : M) (i : Fin s) (hV : V i p = 0) :
    mvfderiv (I := I) (fun y => A y (fun j => V j y)) p (X p) =
      A p (Function.update (fun j => V j p) i (metricCov g (V i) p (X p))) := by
  have h : TotalNabla0SRealizes s (metricCov g) A (metricNabla0S g A) :=
    totalNabla0S_realizes s (metricCov g) A _
  have he := h.eval_smooth_slots X V p
  have hz : metricNabla0S g A p (Fin.cons (X p) (fun j => V j p)) = 0 :=
    (metricNabla0S g A p).map_coord_zero i.succ (by simp [hV])
  rw [hz,Finset.sum_eq_single i] at he
  · exact sub_eq_zero.mp he.symm
  · intro j _ hj
    exact (A p).map_coord_zero i (by rw [Function.update_of_ne (Ne.symm hj)]; exact hV)
  simp

omit [I.Boundaryless] [BoundarylessManifold I M] in
theorem normal_dRic (g : SmoothRiemannianMetric I M) (V X : VF) (x : M)
    (hV : metricCov g V x = 0) (hX : metricCov g X x = 0) :
    mvfderiv (I := I) (fun y => dRic g y (X y) (V y) (V y)) x (X x) =
      metricNabla0S g (metricNabla0S g (metricRicci g)) x
        (vec4 (X x) (X x) (V x) (V x)) := by
  let W : Fin 3 → VF := ![X,V,V]
  have hw (i : Fin 3) : metricCov g (W i) x = 0 := by
    fin_cases i <;> first | exact hX | exact hV
  have he (y : M) : (fun j => W j y) = vec3 (I := I) (X y) (V y) (V y) := by
    funext i; fin_cases i <;> rfl
  have h := Sectional.normal_derivative g (metricNabla0S g (metricRicci g)) W X x hw
  have hh : Fin.cons (X x) (vec3 (I := I) (X x) (V x) (V x)) =
      vec4 (I := I) (X x) (X x) (V x) (V x) := by funext i; fin_cases i <;> rfl
  simp only [he,hh] at h
  exact h


end AncientKRF.TwoPlanes
end
