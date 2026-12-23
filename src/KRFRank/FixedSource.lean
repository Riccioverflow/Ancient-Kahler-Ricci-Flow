import KRFRank.DriftNegative

/-! # The fixed nonpositive space perpendicular to an improving direction -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n

local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}


variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
  {e : ι → TangentSpace (𝓡 n) x}


open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates
variable {γ : ℝ → M} {U W : ∀ s, TangentSpace (𝓡 n) (γ s)}
    {L : ι → ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "Vγ" => velocity (I := I₁) γ
variable {k : ℝ}

theorem weight_combination (hs : gradientRicciSoliton G f 1)
    {d : ι → ℝ} (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Weight G x (e i) (d i)) (c : ι → ℝ) :
    hessFun G f x (combination e c) (combination e c) = ∑ i, d i * (c i)^2 := by
  have hj (i) := weight_hess_eval hs (hd i) (combination e c)
  conv_lhs => arg 1; unfold combination
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,hj,
    combination_coeff he]
  exact Finset.sum_congr rfl fun i _ => by ring

variable [CompactSpace M]

omit [DecidableEq ι] [Fintype ι] in
theorem Weight.fixed_at_cos (hv : Weight G x v b) (hk : IsKahler G J)
    (hs : gradientRicciSoliton G f 1) (hx : gradFun G f x = 0)
    (hc : Real.cos (b*t) = 1) : v ∈ returnSpace (action hk f t) x := by
  have hz : Real.sin (b*t) = 0 := by
    have h := Real.sin_sq_add_cos_sq (b*t)
    rw [hc] at h
    nlinarith
  rw [mem_returnSpace,hv.linearization hk hs hx,hc,hz,one_smul,zero_smul,add_zero]

theorem fixed_source (hk : IsKahler G J) (hs : gradientRicciSoliton G f 1)
    (hx : gradFun G f x = 0) (hv : Weight G x v a) (ha : a ≠ 0)
    {d : ι → ℝ} (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i, Weight G x (e i) (d i)) :
    let S := fixedIndex a d
    ∃ u : ↥S → Tw x, (∀ i j, G.inner x (u i) (u j) = if i = j then 1 else 0) ∧
      (∀ i, u i ∈ returnSpace (action hk f (2*Real.pi/|a|)) x) ∧
      (∀ i, G.inner x v (u i) = 0) ∧
      ∀ c : ↥S → ℝ, a*hessFun G f x (combination u c) (combination u c) ≤ 0 := by
  let S := fixedIndex a d
  let u := fun i : ↥S => e i
  have hh (i : ↥S) := (Finset.mem_filter.mp i.property).2
  have ho (i j : ↥S) : G.inner x (u i) (u j) = if i = j then 1 else 0 := by
    simpa only [u,Subtype.val_inj] using he i j
  refine ⟨u,ho,fun i => (hd i).fixed_at_cos hk hs hx (hh i).1,fun i => ?_,fun c => ?_⟩
  · apply hv.orthogonal (hd i)
    intro he'
    have h := (hh i).2
    rw [← he'] at h
    exact (mul_self_pos.mpr ha).not_ge h
  rw [weight_combination (d := fun i : ↥S => d i) hs ho (fun i => hd i),Finset.mul_sum]
  apply Finset.sum_nonpos
  intro i _
  rw [← mul_assoc]
  exact mul_nonpos_of_nonpos_of_nonneg (hh i).2 (sq_nonneg _)

end Soliton
end AncientKRF
end
