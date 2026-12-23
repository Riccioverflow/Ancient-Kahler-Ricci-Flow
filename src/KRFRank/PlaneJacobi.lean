import KRFRank.PlaneJacobiMatrix

/-! # The parallel involution commutes with the Jacobi evolution -/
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

variable {A : Fin 4 → ∀ t, TangentSpace I (γ t)} {e : Fin 4 → TangentSpace I x}


structure RadialField (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (Y : ∀ t, TangentSpace I (γ t)) : Prop where
  start : Y 0 = 0
  diff : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ (chartRepAt (I := I) γ Y t) t
  diff' : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ
    (chartRepAt (I := I) γ (fun s => covDerivAlong (I := I) g γ Y s) t) t
  ode : ∀ t ∈ Icc (0:ℝ) 1, Jacobi.IsJacobiAt (I := I) g γ Y t

theorem PlaneOrder.jacobi (D : PlaneOrder g J) (h : ProductSlice g J)
    (hγ : ContMDiff Iᵣ I ∞ γ) {Y Z : ∀ t, TangentSpace I (γ t)}
    (hY : RadialField g γ Y) (hZ : RadialField g γ Z)
    (hd : covDerivAlong (I := I) g γ Z 0 =
      D.reflect (γ 0) (covDerivAlong (I := I) g γ Y 0)) :
    ∀ t ∈ Icc (0:ℝ) 1, Z t = D.reflect (γ t) (Y t) := by
  obtain ⟨f,hf,h₁⟩ := D.frame (γ 0)
  obtain ⟨A,h₀,hA,ha⟩ := h.transport_frame hγ zero_lt_one hf
  have hs : D.form (γ 0) (A 0 0) (A 0 0) = 1 := by
    have hz : A 0 0 = f 0 := congrFun h₀ 0
    rw [hz,h₁,hf.toAdapted.contrast_first]
  have hD := D.transport_sign h hγ hA ha hs
  let B := fun i t => signPlane i • A i t
  have hB (i) (t) (ht : t ∈ Icc (0:ℝ) 1) : Stationary g γ (B i) t :=
    (hA i t ht).smul _
  have hc (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      Fintype.card (Fin 4) = Module.finrank ℝ (TangentSpace I (γ t)) := by
    rw [Fintype.card_fin]
    exact h.dim.symm
  obtain ⟨C,hC,hb⟩ := radial_bound hγ hA
  have hm : ∀ t ∈ Icc (0:ℝ) 1, ∀ i,
      g.inner (γ t) (A i t) (Z t) = g.inner (γ t) (B i t) (Y t) := by
    apply Jacobi.jacobi_coord_xfer (I := I) (I' := I) (n := ∞) (by simp)
      g γ g γ A B Z Y hC (fun t _ => hγ t) (fun t _ => hγ t)
      (fun i t ht => (hA i t ht).1) (fun i t ht => (hB i t ht).1)
      (fun i t ht => (hA i t ht).2) (fun i t ht => (hB i t ht).2)
      (fun t ht => (ha t ht).orth) (fun t ht => (ha t ht).toAdapted.signed_orth)
      hc hc hZ.diff hY.diff hZ.diff' hY.diff' hZ.ode hY.ode
      (fun t ht i j => (ha t ht).signed_radial i j _) hb
    · intro i
      rw [hY.start,hZ.start,map_zero,map_zero]
    intro i
    have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
    rw [hd]
    exact (D.reflect_frame (ha 0 ht) (hD 0 ht) i _).trans
      (by simp only [B,map_smul,smul_apply,smul_eq_mul])
  intro t ht
  apply (ha t ht).toAdapted.inner_ext h.dim
  intro i
  exact (hm _ ht i).trans (by
    rw [D.reflect_frame (ha t ht) (hD t ht)]
    simp only [B,map_smul,smul_apply,smul_eq_mul])

end AncientKRF.TwoPlanes
end
