import KRFRank.AngleEndpoint
import KRFRank.PhaseOrder

/-! # An orthogonal change of coordinates that respects fractional turns -/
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


def frameCoordinates (G : SmoothRiemannianMetric I₁ M)
    (e d : ι → Tw x) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun := fun c j => G.inner x (d j) (combination e c)
  map_add' := by
    intro c l
    funext j
    simp only [combination,Pi.add_apply,add_smul,Finset.sum_add_distrib,map_add]
  map_smul' := by
    intro z c
    funext j
    simp only [combination,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    rw [show (∑ i, (z*c i) • e i) = z • combination e c by
      simp only [combination,Finset.smul_sum,smul_smul],map_smul,smul_eq_mul]
    rfl

omit [T2Space M] in
theorem combination_coeff (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (c : ι → ℝ) (i : ι) : G.inner x (e i) (combination e c) = c i := by
  simp [combination,map_sum,map_smul,smul_eq_mul,he]

omit [T2Space M] in
theorem combination_inner (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (c : ι → ℝ) : G.inner x (combination e c) (combination e c) = ∑ i, (c i)^2 := by
  conv_lhs => arg 2; unfold combination
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,G.symm,combination_coeff he,sq]

omit [T2Space M] in
theorem coordinate_norm {d : Module.Basis ι ℝ (Tw x)}
    (he : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0)
    (hd : ∀ i j, G.inner x (d i) (d j) = if i = j then 1 else 0)
    (c : ι → ℝ) : ∑ j, (frameCoordinates G e d c j)^2 = ∑ i, (c i)^2 := by
  rw [← combination_inner hd,← combination_inner he]
  have hh : combination d (frameCoordinates G e d c) = combination e c :=
    orth_coordinates d hd (combination e c)
  rw [hh]

variable [CompactSpace M]

omit [DecidableEq ι] in
theorem coordinate_phase {d : ι → Tw x} {a b : ι → ℝ}
    (hs : gradientRicciSoliton G f 1) (hx : gradFun G f x = 0)
    (he : ∀ i, turns J (action hk f (2*Real.pi/r)) (a i * (2*Real.pi/r)) x (e i))
    (hb : ∀ j, Weight G x (d j) (b j)) (c : ι → ℝ) (z : ℝ) :
    frameCoordinates G e d (phasePart (fun i => Int.fract (a i/r)) z c) =
      phasePart (fun j => Int.fract (b j/r)) z (frameCoordinates G e d c) := by
  funext j
  simp only [frameCoordinates,LinearMap.coe_mk,AddHom.coe_mk,combination,phasePart,
    map_sum,map_smul,smul_eq_mul]
  split
  · next h =>
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hn : G.inner x (d j) (e i) = 0
      · rw [hn,mul_zero,mul_zero]
      have hc := (hb j).spin_angle (hk := hk) hs hx (he i) ((G.symm x (e i) (d j)).trans_ne hn)
      rw [← sub_mul] at hc
      have hh : Int.fract (a i/r) = z := by
        rw [← h]
        unfold Int.fract
        linarith only [phase_quotient hc]
      rw [ite_eq_left hh]
  next h =>
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hn : G.inner x (d j) (e i) = 0
    · rw [hn,mul_zero]
    have hc := (hb j).spin_angle (hk := hk) hs hx (he i) ((G.symm x (e i) (d j)).trans_ne hn)
    rw [← sub_mul] at hc
    have hh : Int.fract (a i/r) ≠ z := by
      intro ha
      apply h
      rw [← ha]
      unfold Int.fract
      linarith only [phase_quotient hc]
    rw [ite_eq_right hh,zero_mul]

end Soliton
end AncientKRF
end
