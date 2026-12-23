import KRFRank.SpectralReflection
import KRFRank.PlaneField

/-! # Parallel transport preserves the whole orthogonal eigenspace decomposition -/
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
open KahlerIdentities Sectional

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {g : SmoothRiemannianMetric I M} {J : TangentJ I M}

set_option maxHeartbeats 1900000

set_option backward.isDefEq.respectTransparency false

variable {x : M} {u v : TangentSpace I x}
local notation "T₄" => TensorField.Tensor0SSpace 4 I

open Filter Set
open scoped Topology
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
variable {γ : ℝ → M}


open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation


open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle
local notation "Rk" => Module.finrank ℝ E
variable {b : Fin (Module.finrank ℝ E) → TangentSpace I x} {ρ : Fin (Module.finrank ℝ E) → ℝ}
    {A : Fin (Module.finrank ℝ E) → ∀ t, TangentSpace I (γ t)}

namespace ParallelForm
variable (D : ParallelForm g J)

omit [CompleteSpace E] [BoundarylessManifold I M]

theorem along (hγ : ContMDiff Iᵣ I ∞ γ)
    {U V : ∀ t, TangentSpace I (γ t)}
    (hu : ∀ t ∈ Icc (0:ℝ) 1, Stationary g γ U t)
    (hv : ∀ t ∈ Icc (0:ℝ) 1, Stationary g γ V t)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    D.form (γ t) (vec2 (U t) (V t)) = D.form (γ 0) (vec2 (U 0) (V 0)) := by
  let f := fun s => D.form (γ s) (vec2 (U s) (V s))
  let W : Fin 2 → ∀ s, TangentSpace I (γ s) := ![U,V]
  have he (s : ℝ) : (fun i => W i s) = vec2 (I := I) (U s) (V s) := by
    funext i; fin_cases i <;> rfl
  have hd (s) (hs : s ∈ Icc (0:ℝ) 1) : HasDerivWithinAt f 0 (Icc 0 1) s := by
    have hw (i : Fin 2) : Stationary g γ (W i) s := by
      fin_cases i
      · exact hu s hs
      exact hv s hs
    have h := stationary_derivative D.form hγ W hw
    simp only [he,D.parallel] at h
    exact h.hasDerivWithinAt
  refine (convex_Icc (0:ℝ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := f) (fun s hs => (hd s hs).differentiableWithinAt) ?_ ht ⟨le_rfl,zero_le_one⟩
  intro s hs
  rw [(hd s hs).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one s hs)]
  simp

omit [I.Boundaryless] in
theorem frame_of_entries
    (ho : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (he : ∀ i j, D.form x (vec2 (b i) (b j)) = ρ i * g.inner x (b i) (b j)) :
    D.Frame x b ρ := by
  have hi : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hh := congrArg (g.inner x (b i)) ha
    simpa [map_sum,map_smul,smul_eq_mul,ho] using hh
  have hdim : Fintype.card (Fin Rk) = Module.finrank ℝ (TangentSpace I x) := Fintype.card_fin _
  let f := basisOfLinearIndependentOfCardEqFinrank' b hi hdim
  have hf : ⇑f = b := coe_basisOfLinearIndependentOfCardEqFinrank' b hi hdim
  refine ⟨ho,fun i z => ?_⟩
  change formAt D.form x (b i) z = _
  rw [← f.sum_repr z]
  simp only [map_sum,map_smul,smul_eq_mul,hf,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ * D.form x (vec2 (b i) (b j)) = _
  rw [he,mul_left_comm]

theorem transport_frame (hγ : ContMDiff Iᵣ I ∞ γ)
    {e : Fin Rk → TangentSpace I (γ 0)} (he : D.Frame (γ 0) e ρ) :
    ∃ A : Fin Rk → ∀ s, TangentSpace I (γ s), (fun i => A i 0) = e ∧
      (∀ i, ∀ t ∈ Icc (0:ℝ) 1, Stationary g γ (A i) t) ∧
      ∀ t ∈ Icc (0:ℝ) 1, D.Frame (γ t) (fun i => A i t) ρ := by
  choose A h₀ ha _hJ using fun i => transport_line_on D.kahler hγ zero_lt_one (e i)
  refine ⟨A,funext h₀,ha,fun t ht => D.frame_of_entries (fun i j => ?_) (fun i j => ?_)⟩
  · rw [Stationary.inner_const hγ (ha i) (ha j) t ht,h₀,h₀,he.orth]
  rw [D.along hγ (ha i) (ha j) t ht,Stationary.inner_const hγ (ha i) (ha j) t ht,
    h₀,h₀,he.eigen]

end ParallelForm
end AncientKRF.TwoPlanes
end
