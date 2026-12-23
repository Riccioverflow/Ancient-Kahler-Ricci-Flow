import KRFRank.SpectralReflection
import KRFRank.FormCommutator

/-! # Vanishing of the mixed components of curvature between eigenspaces -/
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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
local notation "TF" => Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞)


open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem
open DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
local notation "Fn" => C^∞⟮I,M;ℝ⟯


variable {B : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2} {c d : ℝ}

local notation "Rk" => Module.finrank ℝ E
variable {a : ℝ} {b : Fin (Module.finrank ℝ E) → TangentSpace I x} {ρ : Fin (Module.finrank ℝ E) → ℝ}

open RicciIdentity.Tensor0S

omit [BoundarylessManifold I M] in
theorem form_mixed_commutator (hk : IsKahler g J) (p q : TangentSpace I x)
    (hu : ∀ z, B x (vec2 z u) = c * g.inner x u z)
    (hv : ∀ z, B x (vec2 v z) = d * g.inner x v z) :
    let A := metricNabla0S g (metricNabla0S g B) x
    A (vec4 p q v u) - A (vec4 q p v u) = (d-c) * paperRm g x p q u v := by
  have hm := form_ricci_identity g B x p q (vec2 v u)
  have h₁ (z : TangentSpace I x) : oneFormAtSlot0S (B x) (vec2 v u) 0 (fun _ => z) =
      c * g.inner x u z := by
    rw [oneFormAtSlot0S_apply,← hu]
    congr 1
    funext i; fin_cases i <;> rfl
  have h₂ (z : TangentSpace I x) : oneFormAtSlot0S (B x) (vec2 v u) 1 (fun _ => z) =
      d * g.inner x v z := by
    rw [oneFormAtSlot0S_apply,← hv]
    congr 1
    funext i; fin_cases i <;> rfl
  have ht (a b : TangentSpace I x) : metricTraceInput (I := I) a b (vec2 v u) =
      vec4 (I := I) a b v u := by funext i; fin_cases i <;> rfl
  rw [ht,ht,curvatureAction0SAt,Fin.sum_univ_two,form_eigen_action h₁,
    form_eigen_action h₂] at hm
  have h : paperRm g x p q v u = -paperRm g x p q u v := by
    rw [(hk.identities x).pair p q v u,(hk.identities x).skew v u,(hk.identities x).pair u v p q]
  dsimp only
  rw [hm]
  unfold paperRm at h ⊢
  change -metricRm04 g x (vec4 p q v u) = - -metricRm04 g x (vec4 p q u v) at h
  change _ = (d-c) * -metricRm04 g x (vec4 p q u v)
  change -(c * metricRm04 g x (vec4 p q v u) + d * metricRm04 g x (vec4 p q u v)) = _
  linarith only [congrArg (c * ·) h]

namespace ParallelForm
variable (D : ParallelForm g J)

omit [BoundarylessManifold I M]

theorem mixed {p q : TangentSpace I x}
    (hu : ∀ z, D.form x (vec2 u z) = c * g.inner x u z)
    (hv : ∀ z, D.form x (vec2 v z) = d * g.inner x v z)
    (hne : d ≠ c) : paperRm g x p q u v = 0 := by
  have h := form_mixed_commutator (B := D.form) (u := u) (v := v) D.kahler p q
    (fun z => (D.symm x z u).trans (hu z)) hv
  let A := metricNabla0S g D.form
  have h₀ : A = 0 := by
    ext y : 1
    exact D.parallel y
  have h₂ : metricNabla0S g A = 0 := by
    have he : A = A - A := by rw [sub_self]; exact h₀
    rw [he,metricNabla0S_sub,sub_self]
  dsimp only at h
  change metricNabla0S g (metricNabla0S g D.form) = 0 at h₂
  rw [h₂] at h
  apply (mul_eq_zero.mp (show (d-c) * paperRm g x p q u v = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hne)
  rw [← h]
  exact sub_self (0:ℝ)

theorem radial_zero (he : D.Frame x b ρ) (i j : Fin Rk) (hij : ρ i ≠ ρ j)
    (z : TangentSpace I x) : paperRm g x (b j) z z (b i) = 0 := by
  have k := D.kahler.identities x
  let L : TangentSpace I x →ₗ[ℝ] ℝ :=
    { toFun := fun u => paperRm g x u (b j) z (b i)
      map_add' := fun _ _ => k.add _ _ _ _ _
      map_smul' := fun _ _ => paperRm_smul g x _ _ _ _ _ }
  rw [k.skew,neg_eq_zero]
  change L z = 0
  rw [← he.coordinates z,map_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [map_smul]
  suffices L (b l) = 0 by rw [this,smul_zero]
  change paperRm g x (b l) (b j) z (b i) = 0
  by_cases h : ρ j = ρ l
  · have hc := k.cyclic (b l) (b j) z (b i)
    rw [D.mixed (he.eigen l) (he.eigen i) (h ▸ hij),
      D.mixed (he.eigen j) (he.eigen i) hij,add_zero,add_zero] at hc
    exact hc
  rw [k.pair]
  exact D.mixed (he.eigen l) (he.eigen j) h

end ParallelForm
end AncientKRF.TwoPlanes
end
