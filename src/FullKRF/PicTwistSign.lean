import FullKRF.PicTwistKahler

/-! # Transferring a Kähler structure when only pointwise signs are known -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent
open DifferentialGeometry.Geometry.TensorField.Coordinates
open ComplexStructure
namespace FixedTwist
local notation "𝕁" => J x
local notation "𝕋" => paperRm G x

variable {K : TangentJ (𝓡 n) M} {G' : SmoothRiemannianMetric (𝓡 n) M}
omit [SigmaCompactSpace M]

omit [T2Space M] in
theorem opposite (hk : IsKahler G J) : IsKahler G (-J) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro y v
    simp only [Pi.neg_apply,LinearMap.neg_apply,map_neg,neg_neg,hk.square]
  · intro y v w
    simp only [Pi.neg_apply,LinearMap.neg_apply,map_neg,neg_apply,neg_neg,hk.orthogonal]
  · intro Y hY
    let W : SmoothField Iₙ M := ⟨fun y => J y (Y y),hk.smooth Y hY⟩
    exact (-W).contMDiff
  intro Y hY y v
  let W : SmoothField Iₙ M := ⟨fun y => J y (Y y),hk.smooth Y hY⟩
  let D := leviCivitaConnection G
  have ha := D.isCovariantDerivativeOnUniv.smul_const (-1:ℝ)
    (W.contMDiff.mdifferentiable (by simp) y)
  have hh : D ((-1:ℝ) • W : SmoothField Iₙ M) y v = (-1:ℝ) • D W y v := congr($ha v)
  rw [neg_one_smul,neg_one_smul] at hh
  change D (-W) y v = -J y (D Y y v)
  exact hh.trans (congrArg Neg.neg (hk.parallel Y hY y v))

theorem closed_equal [T2Space (TangentBundle Iₙ M)]
    (hj : IsKahler G J) (hk : IsKahler G' K) : IsClosed {y | J y = K y} := by
  let act (A : TangentJ Iₙ M) (X : SmoothField Iₙ M) (y : M) : TangentBundle Iₙ M :=
    ⟨y,A y (X y)⟩
  have he : {y | J y = K y} = ⋂ X : SmoothField Iₙ M, {y | act J X y = act K X y} := by
    ext y
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · intro hh X; simp only [act,hh]
    intro hh
    apply LinearMap.ext
    intro v
    obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := Iₙ) (F := Eₙ)
      (V := (TangentSpace Iₙ : M → Type _)) (n := (⊤ : ℕ∞)) y v
    rw [← hX]
    exact (Bundle.TotalSpace.mk_inj.mp (hh X))
  rw [he]
  exact isClosed_iInter fun X =>
    isClosed_eq (hj.smooth X X.contMDiff).continuous (hk.smooth X X.contMDiff).continuous

theorem sign [ConnectedSpace M] (hj : IsKahler G J) (hk : IsKahler G' K)
    (hd : 3 ≤ n) (hs : ∀ y, K y = J y ∨ K y = -J y) : IsKahler G' J := by
  let : IsManifold Iₙ 1 M := IsManifold.of_le (I := Iₙ) (n := ∞) (by decide)
  let : T2Space (TangentBundle Iₙ M) := inferInstance
  have hU := closed_equal hk hj
  have hV := closed_equal hk (opposite hj)
  have he : {y | K y = J y}ᶜ = {y | K y = (-J) y} := by
    ext y
    change (¬ K y = J y) ↔ K y = -J y
    refine ⟨fun hn => (hs y).resolve_left hn,?_⟩
    intro hn hy
    have hdim : 0 < Module.finrank ℝ (TangentSpace Iₙ y) := by
      change 0 < rnk
      rw [finrank_euclideanSpace_fin]
      omega
    let : Nontrivial (TangentSpace Iₙ y) := Module.nontrivial_of_finrank_pos hdim
    obtain ⟨v,hv⟩ := exists_ne (0 : TangentSpace Iₙ y)
    have hh := LinearMap.congr_fun (hy.symm.trans hn) (J y v)
    rw [LinearMap.neg_apply,hj.square,neg_neg] at hh
    have hq := congrArg (G.inner y v) hh
    rw [map_neg] at hq
    linarith only [hq,G.pos y v hv]
  have hc : IsClopen {y | K y = J y} := ⟨hU,isClosed_compl_iff.mp (by rw [he]; exact hV)⟩
  rcases isClopen_iff.mp hc with h|h
  · have he' : K = -J := by
      funext y
      change y ∈ {y | K y = (-J) y}
      rw [← he,h,compl_empty]
      trivial
    rw [he'] at hk
    simpa only [neg_neg] using opposite hk
  have he' : K = J := funext fun y => show y ∈ {y | K y = J y} by rw [h]; trivial
  rwa [← he']

end FixedTwist

end Jacobi
end Deform
end Isotropic

end Paper
end AncientKRF
end
