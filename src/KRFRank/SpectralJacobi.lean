import KRFRank.SpectralRadial

/-! # Jacobi evolution and covariant differentiation in a parallel splitting -/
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

theorem jacobi [NeZero (Module.finrank ℝ E)]
    (hγ : ContMDiff Iᵣ I ∞ γ) {Y Z : ∀ t, TangentSpace I (γ t)}
    (hY : RadialField g γ Y) (hZ : RadialField g γ Z)
    (hd : covDerivAlong (I := I) g γ Z 0 =
      D.reflect (γ 0) (covDerivAlong (I := I) g γ Y 0)) :
    ∀ t ∈ Icc (0:ℝ) 1, Z t = D.reflect (γ t) (Y t) := by
  obtain ⟨f,r,hf⟩ := D.frame (γ 0)
  obtain ⟨A,_,hA,ha⟩ := D.transport_frame hγ hf
  let B := fun i t => (D.sign (r i)) • A i t
  have hB (i) (t) (ht : t ∈ Icc (0:ℝ) 1) : Stationary g γ (B i) t :=
    (hA i t ht).smul _
  have hc (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      Fintype.card (Fin Rk) = Module.finrank ℝ (TangentSpace I (γ t)) := by
    rw [Fintype.card_fin]
    rfl
  obtain ⟨C,hC,hb⟩ := radial_bound hγ hA
  have hm : ∀ t ∈ Icc (0:ℝ) 1, ∀ i,
      g.inner (γ t) (A i t) (Z t) = g.inner (γ t) (B i t) (Y t) := by
    apply Jacobi.jacobi_coord_xfer (I := I) (I' := I) (n := ∞) (by simp)
      g γ g γ A B Z Y hC (fun t _ => hγ t) (fun t _ => hγ t)
      (fun i t ht => (hA i t ht).1) (fun i t ht => (hB i t ht).1)
      (fun i t ht => (hA i t ht).2) (fun i t ht => (hB i t ht).2)
      (fun t ht => (ha t ht).orth) (fun t ht => D.signed_orth (ha t ht))
      hc hc hZ.diff hY.diff hZ.diff' hY.diff' hZ.ode hY.ode
      (fun t ht i j => D.signed_radial (ha t ht) i j _) hb
    · intro i
      rw [hY.start,hZ.start,map_zero,map_zero]
    intro i
    have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    rw [hd]
    exact (D.reflect_frame (ha 0 ht) i _).trans
      (by simp only [B,map_smul,smul_apply,smul_eq_mul])
  intro t ht
  apply (ha t ht).inner_ext
  intro i
  exact (hm _ ht i).trans (by
    rw [D.reflect_frame (ha t ht)]
    simp only [B,map_smul,smul_apply,smul_eq_mul])

omit [CompleteSpace E] [BoundarylessManifold I M] in
theorem pure_derivative {c : ℝ} (hγ : ContMDiff Iᵣ I ∞ γ)
    {Y : ∀ t, TangentSpace I (γ t)}
    (hd : DifferentiableAt ℝ (chartRepAt (I := I) γ Y 0) 0)
    (hp : ∀ t, D.reflect (γ t) (Y t) = c • Y t) :
    D.reflect (γ 0) (covDerivAlong (I := I) g γ Y 0) =
      c • covDerivAlong (I := I) g γ Y 0 := by
  obtain ⟨f,r,hf⟩ := D.frame (γ 0)
  obtain ⟨A,_,hA,ha⟩ := D.transport_frame hγ hf
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  apply (ha 0 ht).inner_ext
  intro i
  rw [D.reflect_frame (ha 0 ht),map_smul,smul_eq_mul]
  have hh := Jacobi.parInner_deriv (n := ∞) (by simp) g γ (A i) Y 0
    (hγ 0) (hA i 0 ht).1 hd (hA i 0 ht).2
  have he (t) (hy : t ∈ Icc (0:ℝ) 1) :
      (D.sign (r i)) * g.inner (γ t) (A i t) (Y t) = c * g.inner (γ t) (A i t) (Y t) := by
    have hh' := D.reflect_frame (ha _ hy) i (Y t)
    rw [hp,map_smul,smul_eq_mul] at hh'
    exact hh'.symm
  have hun := uniqueDiffOn_Icc zero_lt_one 0 ht
  exact (((hh.const_mul (D.sign (r i))).hasDerivWithinAt.congr
    (fun z hz => (he z hz).symm) (he 0 ht).symm).derivWithin hun).symm.trans
    ((hh.const_mul c).hasDerivWithinAt.derivWithin hun)

end ParallelForm
end AncientKRF.TwoPlanes
end
