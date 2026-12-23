import KRFRank.SolitonBisection

/-! # Strict increase of Ricci on parallel vectors along the potential gradient -/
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


variable {y : M} {b t : ℝ} {γ : ℝ → M}
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction


variable {f : C^∞⟮I,M;ℝ⟯} {σ : ℝ} {U : ∀ t, TangentSpace I (γ t)}

variable [SigmaCompactSpace M] [NeZero (Module.finrank ℝ E)]

theorem gradient_ricci_derivative (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f σ) (hγ : ContMDiff Iᵣ I ∞ γ)
    (hd : mfderiv Iᵣ I γ t (1:ℝ) = gradientFun g f (γ t)) (hu : Stationary g γ U t) :
    HasDerivAt (fun r => ricciTensor g (γ r) (U r) (U r))
      (bisec (paperRm g (γ t)) (J (γ t)) (U t) (gradientFun g f (γ t))) t := by
  let V : Fin 2 → ∀ r, TangentSpace I (γ r) := fun _ => U
  have h := stationary_derivative (metricRicci g) hγ V (fun _ => hu)
  have he (s : ℝ) : (fun i => V i s) = vec2 (I := I) (U s) (U s) := by
    funext i; fin_cases i <;> rfl
  have hh (w : TangentSpace I (γ t)) : Fin.cons w (vec2 (I := I) (U t) (U t)) =
      vec3 (I := I) w (U t) (U t) := by funext i; fin_cases i <;> rfl
  simp only [he,hh,hd,metricRicci_apply,metricRicciAt_apply_eq_ricciTensor] at h
  rw [← soliton_gradient_ricci hk hc hs]
  exact h

theorem gradient_ricci_increases (hk : IsKahler g J) (hc : RiemannianMetricComplete g)
    (hs : gradientRicciSoliton g f σ) (hb : StrictBK g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) (h₀ : 0 < b)
    (hd : ∀ t ∈ Icc 0 b, mfderiv Iᵣ I γ t (1:ℝ) = gradientFun g f (γ t))
    (hn : ∀ t ∈ Ioo 0 b, gradientFun g f (γ t) ≠ 0)
    (hu : ∀ t ∈ Icc 0 b, Stationary g γ U t) (hp : U 0 ≠ 0) :
    ricciTensor g (γ 0) (U 0) (U 0) < ricciTensor g (γ b) (U b) (U b) := by
  have he (t) (ht : t ∈ Icc 0 b) :=
    gradient_ricci_derivative hk hc hs hγ (hd t ht) (hu t ht)
  have hh : StrictMonoOn (fun t => ricciTensor g (γ t) (U t) (U t)) (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (he t ht).continuousAt.continuousWithinAt)
    intro t ht
    have ht' := interior_subset ht
    rw [interior_Icc] at ht
    have hz : U t ≠ 0 := by
      have hpos := (g.pos _ _ hp).trans_eq (Stationary.inner_const hγ hu hu t ht').symm
      intro h
      rw [h,map_zero] at hpos
      exact lt_irrefl _ hpos
    exact (hb _ _ _ hz (hn t ht)).trans_eq (he t ht').deriv.symm
  exact hh (left_mem_Icc.mpr h₀.le) (right_mem_Icc.mpr h₀.le) h₀


end AncientKRF.TwoPlanes
end
