import KRFRank.FormSpectrum
import KRFRank.PlaneInvolution

/-! # Orthogonal reflection in any eigenspace of a parallel symmetric tensor -/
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

structure ParallelForm (g : SmoothRiemannianMetric I M) (J : TangentJ I M) where
  kahler : IsKahler g J
  form : Tensor0SField (𝕜 := ℝ) (I := I) (M := M) (n := ∞) 2
  symm : ∀ x u v, form x (vec2 u v) = form x (vec2 v u)
  parallel : ∀ x, metricNabla0S g form x = 0
  level : ℝ

namespace ParallelForm
variable (D : ParallelForm g J)

structure Frame (D : ParallelForm g J) (x : M) (b : Fin Rk → TangentSpace I x)
    (ρ : Fin Rk → ℝ) : Prop where
  orth : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0
  eigen : ∀ i z, D.form x (vec2 (b i) z) = ρ i * g.inner x (b i) z

omit [I.Boundaryless] [BoundarylessManifold I M] [CompleteSpace E]

theorem frame (x : M) : ∃ b ρ, D.Frame x b ρ := by
  obtain ⟨f,r,hf,hr⟩ := form_spectrum g (D.symm x)
  exact ⟨f,r,hf,hr⟩

theorem Frame.basis {D : ParallelForm g J} (h : D.Frame x b ρ) :
    ∃ f : Module.Basis (Fin Rk) ℝ (TangentSpace I x), ⇑f = b := by
  have hi : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have he := congrArg (g.inner x (b i)) ha
    simpa [map_sum,map_smul,smul_eq_mul,h.orth] using he
  have hdim : Fintype.card (Fin Rk) = Module.finrank ℝ (TangentSpace I x) := Fintype.card_fin _
  exact ⟨basisOfLinearIndependentOfCardEqFinrank' b hi hdim,
    coe_basisOfLinearIndependentOfCardEqFinrank' b hi hdim⟩

theorem Frame.coordinates {D : ParallelForm g J} (h : D.Frame x b ρ)
    (w : TangentSpace I x) : ∑ i, g.inner x (b i) w • b i = w := by
  obtain ⟨f,rfl⟩ := h.basis
  exact orth_coordinates f h.orth w

theorem Frame.inner_ext {D : ParallelForm g J} (h : D.Frame x b ρ)
    {z w : TangentSpace I x} (hm : ∀ i, g.inner x (b i) z = g.inner x (b i) w) :
    z = w := by
  have hz := h.coordinates z
  simp only [hm] at hz
  exact hz.symm.trans (h.coordinates w)

def sign (r : ℝ) : ℝ := if r = D.level then 1 else -1

theorem sign_sq (r : ℝ) : D.sign r * D.sign r = 1 := by
  unfold sign
  split <;> norm_num

def reflect (x : M) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  let f := (D.frame x).choose
  let r := (D.frame x).choose_spec.choose
  ∑ i, D.sign (r i) • (g.inner x (f i)).smulRight (f i)

theorem reflect_inner (hu : ∀ z, D.form x (vec2 u z) = a * g.inner x u z)
    (v : TangentSpace I x) :
    g.inner x u (D.reflect x v) = D.sign a * g.inner x u v := by
  let f := (D.frame x).choose
  let r := (D.frame x).choose_spec.choose
  have hf : D.Frame x f r := (D.frame x).choose_spec.choose_spec
  conv_rhs => arg 2; rw [← hf.coordinates v]
  simp only [reflect,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    map_smul,map_sum,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : r i = a
  · dsimp only [f,r] at *
    rw [ha]
  have hz : g.inner x u (f i) = 0 := by
    apply (mul_eq_zero.mp (show (r i-a) * g.inner x u (f i) = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr ha)
    rw [sub_mul,← hu,D.symm x u,hf.eigen,g.symm x (f i),sub_self]
  dsimp only [f] at hz ⊢
  simp only [hz,mul_zero]

theorem reflect_frame (he : D.Frame x b ρ) (i : Fin Rk) (v : TangentSpace I x) :
    g.inner x (b i) (D.reflect x v) = D.sign (ρ i) * g.inner x (b i) v :=
  D.reflect_inner (he.eigen i) v

theorem involutive (x : M) (v : TangentSpace I x) :
    D.reflect x (D.reflect x v) = v := by
  obtain ⟨f,r,hf⟩ := D.frame x
  apply hf.inner_ext
  intro i
  rw [D.reflect_frame hf,D.reflect_frame hf,← mul_assoc,D.sign_sq,one_mul]

theorem reflect_symm (x : M) (u v : TangentSpace I x) :
    g.inner x u (D.reflect x v) = g.inner x v (D.reflect x u) := by
  simp only [reflect,sum_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    map_smul,map_sum,smul_eq_mul,g.symm x u,g.symm x v]
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (mul_comm _ _)

theorem isometry (x : M) (u v : TangentSpace I x) :
    g.inner x (D.reflect x u) (D.reflect x v) = g.inner x u v := by
  rw [D.reflect_symm,D.involutive,g.symm]

theorem orthogonal (hc : c*d = -1)
    (hu : D.reflect x u = c • u) (hv : D.reflect x v = d • v) :
    g.inner x u v = 0 := by
  have he := D.isometry x u v
  rw [hu,hv] at he
  simp only [map_smul,smul_apply,smul_eq_mul] at he
  have hm := congrArg (fun z => z * g.inner x u v) hc
  linarith only [hm,he]

end ParallelForm
end AncientKRF.TwoPlanes
end
