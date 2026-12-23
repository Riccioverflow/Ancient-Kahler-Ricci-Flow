import FullKRF.PicBlockPure

/-! # Jacobi fields intertwine under a parallel reflection -/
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
namespace Paper
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable [SigmaCompactSpace M] {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

variable {t s b : ℝ}

namespace Isotropic
open scoped ComplexConjugate
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.Operator
open TwoPlanes
variable {x : M} {α δ L : ℝ} {d : ℕ}
local notation "Tx" => TangentSpace (𝓡 n) x
local notation "Cx" => TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x
variable {u v : TangentSpace (𝓡 n) x × TangentSpace (𝓡 n) x}
    {e : Module.Basis (Fin d) ℝ (TangentSpace (𝓡 n) x)}

open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open Pinching
local notation "rnk" => Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
local notation "Iₙ" => (𝓡 n)
local notation "gₜ" => F.S.metric t
namespace Deform

open CurvatureTrace Continuation
open DifferentialGeometry.Geometry.Metric
namespace Jacobi
local notation "EndX" => Tx →L[ℝ] Tx
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "FEnd" => Eₙ →L[ℝ] Eₙ
variable {y z₀ : M} {P Q : TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x}
    {A : TangentSpace (𝓡 n) x ≃ₗ[ℝ] TangentSpace (𝓡 n) y}
    {S : Set M} {X : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) → SmoothField (𝓡 n) M}
    {L : ∀ y : M, TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y}

open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Construction
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Comparison.Variation
open DifferentialGeometry.Geometry.Exponential
open DifferentialGeometry.Geometry.Comparison.Variation.SecondVariation
variable {γ : ℝ → M} {U V : ∀ t, TangentSpace (𝓡 n) (γ t)}
    {D : TangentReflection G}

omit [SigmaCompactSpace M] in
theorem Reflects.parallel [NeZero n] (h : Reflects G D) : D.Parallel := by
  let : NeZero rnk := ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne _⟩
  refine ⟨h.orth,?_,?_⟩
  · intro c γ hγ Y hd hp
    exact h.pure hγ hd hp
  intro γ hγ Y Z hY hZ hd
  let : NeZero (Module.finrank ℝ (TangentSpace Iₙ (γ 0))) := (inferInstance : NeZero rnk)
  obtain ⟨e,he⟩ := exists_orthonormal_basis G (γ 0)
  obtain ⟨A,h₀,hdA,hpA,ha⟩ := exists_parallel_orthonormal_frame_of_contMDiff G γ
    (N := 2) le_rfl (hγ.of_le (by decide)) zero_lt_one e he
  have ho (i j) : G.inner (γ 0) (D.reflect (γ 0) (e i)) (D.reflect (γ 0) (e j)) =
      if i = j then 1 else 0 := by
    rw [h.symm,h.orth.involutive,he]
  obtain ⟨B,h₁,hdB,hpB,hb⟩ := exists_parallel_orthonormal_frame_of_contMDiff G γ
    (N := 2) le_rfl (hγ.of_le (by decide)) zero_lt_one (fun i => D.reflect (γ 0) (e i)) ho
  have hA (i) (t) (ht : t ∈ Icc (0:ℝ) 1) : Stationary G γ (A i) t := ⟨hdA i t ht,hpA i t ht⟩
  have hv (t) (ht : t ∈ Icc (0:ℝ) 1) (i) : B i t = D.reflect (γ t) (A i t) :=
    h.along hγ (U := A i) (V := B i) (hA i)
      (fun r hr => ⟨hdB i r hr,hpB i r hr⟩) (by rw [h₁,h₀]) t ht
  have hc (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) :
      Fintype.card (Fin (Module.finrank ℝ (TangentSpace Iₙ (γ 0)))) =
      Module.finrank ℝ (TangentSpace Iₙ (γ t)) := by
    rw [Fintype.card_fin]
    rfl
  obtain ⟨C,hC,hu⟩ := ParallelForm.radial_bound hγ hA
  have hm : ∀ t ∈ Icc (0:ℝ) 1, ∀ i,
      G.inner (γ t) (A i t) (Z t) = G.inner (γ t) (B i t) (Y t) := by
    apply Comparison.Variation.Jacobi.jacobi_coord_xfer (I := Iₙ) (I' := Iₙ) (n := ∞) (by simp)
      G γ G γ A B Z Y hC (fun t _ => hγ t) (fun t _ => hγ t) hdA hdB hpA hpB ha hb
      hc hc hZ.diff hY.diff hZ.diff' hY.diff' hZ.ode hY.ode (by
        intro t ht i j
        rw [hv t ht,hv t ht]
        exact h.radial _ _ _ _) hu
    · intro i
      rw [hY.start,hZ.start,map_zero,map_zero]
    intro i
    rw [hd,h₀,h₁,h.symm]
  intro t ht
  apply Reflects.ext_orth (a := fun i => A i t) (ha t ht)
  intro i
  rw [hm t ht i,hv t ht i,h.symm]

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
