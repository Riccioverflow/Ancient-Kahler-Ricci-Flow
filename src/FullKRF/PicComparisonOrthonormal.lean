import FullKRF.PicComparisonFrame

/-! # Existence and coordinate characterization of orthonormal frames -/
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
set_option maxHeartbeats 410000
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

open Rigidity Einstein
namespace Comparison
variable {D : ∀ x : M, Rigidity.Operator (TangentSpace (𝓡 n) x)}

open Simons Simons.Reaction
open scoped RealInnerProductSpace
variable {P₀ : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡 n) x} {c : ℝ}
local notation "e₀" => stdOrthonormalBasis ℝ Eₙ
local notation "soV" => generators (innerₗ Eₙ)
local notation "Curv" => Rigidity.Operator Eₙ

omit [SigmaCompactSpace M] [T2Space M]

theorem frame_of_orth
    (he : ∀ i j : Fin rnk, G.inner x (P₀ (e₀ i)) (P₀ (e₀ j)) = if i = j then 1 else 0) :
    IsFrame G (x := x) P₀ := by
  let B := (G.inner x).toBilinForm.compl₁₂ P₀.toLinearMap P₀.toLinearMap
  have hb : B = innerₗ Eₙ := by
    apply (e₀).toBasis.ext
    intro i
    apply (e₀).toBasis.ext
    intro j
    exact (he i j).trans (orthonormal_iff_ite.mp (e₀).orthonormal i j).symm
  intro a b
  exact LinearMap.congr_fun (LinearMap.congr_fun hb a) b

theorem frame_of_vectors (u : Fin rnk → Tx)
    (he : ∀ i j, G.inner x (u i) (u j) = if i = j then 1 else 0) :
    ∃ P : Eₙ ≃ₗ[ℝ] Tx, IsFrame G (x := x) P ∧ ∀ i, P (e₀ i) = u i := by
  have hi : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have hh := congrArg (G.inner x (u i)) ha
    simpa [map_sum,map_smul,smul_eq_mul,he] using hh
  have hdim : Fintype.card (Fin rnk) = Module.finrank ℝ Tx := Fintype.card_fin _
  let b := basisOfLinearIndependentOfCardEqFinrank' u hi hdim
  have hb : ⇑b = u := coe_basisOfLinearIndependentOfCardEqFinrank' u hi hdim
  let P := (e₀).toBasis.equiv b (Equiv.refl _)
  have hh (i) : P (e₀ i) = u i := by
    change ((e₀).toBasis.equiv b (Equiv.refl _)) ((e₀).toBasis i) = u i
    rw [Module.Basis.equiv_apply]
    exact congrFun hb i
  refine ⟨P,frame_of_orth (P₀ := P) (x := x) ?_,hh⟩
  intro i j
  rw [hh,hh,he]

theorem exists_frame (G : SmoothRiemannianMetric Iₙ M) (x : M) :
    ∃ P : Eₙ ≃ₗ[ℝ] TangentSpace Iₙ x, IsFrame G (x := x) P := by
  obtain ⟨b,hb⟩ := exists_orthonormal_basis G x
  obtain ⟨P,hP,_⟩ := frame_of_vectors (G := G) (x := x) b hb
  exact ⟨P,hP⟩

end Comparison


end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
