import FullKRF.PicBlockNatural

/-! # Covariant derivatives in the two eigenspaces of a transported reflection -/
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

omit [SigmaCompactSpace M]
namespace Reflects
theorem pure (h : Reflects G D) {c : ℝ} (hγ : ContMDiff Iᵣ Iₙ ∞ γ)
    {Y : ∀ t, TangentSpace Iₙ (γ t)}
    (hd : DifferentiableAt ℝ (chartRepAt (I := Iₙ) γ Y 0) 0)
    (hp : ∀ t, D.reflect (γ t) (Y t) = c • Y t) :
    D.reflect (γ 0) (covDerivAlong (I := Iₙ) G γ Y 0) =
      c • covDerivAlong (I := Iₙ) G γ Y 0 := by
  apply inner_ext G
  intro u
  obtain ⟨A,hA,hdA,hpA⟩ := Construction.exists_parallel_transport_on_Icc G γ
    (N := 2) le_rfl (hγ.of_le (by decide)) zero_lt_one u
  obtain ⟨B,hB,hdB,hpB⟩ := Construction.exists_parallel_transport_on_Icc G γ
    (N := 2) le_rfl (hγ.of_le (by decide)) zero_lt_one (D.reflect (γ 0) u)
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have hhA := Comparison.Variation.Jacobi.parInner_deriv (n := ∞) (by simp) G γ A Y 0
    (hγ 0) (hdA 0 ht) hd (hpA 0 ht)
  have hhB := Comparison.Variation.Jacobi.parInner_deriv (n := ∞) (by simp) G γ B Y 0
    (hγ 0) (hdB 0 ht) hd (hpB 0 ht)
  have he (r) (hr : r ∈ Icc (0:ℝ) 1) :
      G.inner (γ r) (B r) (Y r) = c * G.inner (γ r) (A r) (Y r) := by
    have hv := h.along hγ (U := A) (V := B)
      (fun t h => ⟨hdA t h,hpA t h⟩) (fun t h => ⟨hdB t h,hpB t h⟩)
      (by rw [hA,hB]) r hr
    rw [hv,h.symm,hp,map_smul,smul_eq_mul]
  have hun := uniqueDiffOn_Icc zero_lt_one 0 ht
  have hres := ((hhB.hasDerivWithinAt.congr (fun z hz => (he z hz).symm)
    (he 0 ht).symm).derivWithin hun).symm.trans ((hhA.const_mul c).hasDerivWithinAt.derivWithin hun)
  rw [hB,hA,h.symm] at hres
  rw [map_smul,smul_eq_mul]
  exact hres

omit [T2Space M] in
theorem ext_orth {a : Fin rnk → Tx}
    (ho : ∀ i j, G.inner x (a i) (a j) = if i = j then 1 else 0)
    {u v : Tx} (he : ∀ i, G.inner x (a i) u = G.inner x (a i) v) : u = v := by
  have hi : LinearIndependent ℝ a := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hh := congrArg (G.inner x (a i)) hc
    simpa [map_sum,map_smul,smul_eq_mul,ho] using hh
  have hd : Fintype.card (Fin rnk) = Module.finrank ℝ Tx := Fintype.card_fin _
  let e := basisOfLinearIndependentOfCardEqFinrank' a hi hd
  have hb : ⇑e = a := coe_basisOfLinearIndependentOfCardEqFinrank' a hi hd
  have hf : ∀ i j, G.inner x (e i) (e j) = if i = j then 1 else 0 := by rwa [hb]
  rw [← hb] at he
  exact (orth_coordinates e hf u).symm.trans
    (by simp only [he]; exact orth_coordinates e hf v)

end Reflects

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
