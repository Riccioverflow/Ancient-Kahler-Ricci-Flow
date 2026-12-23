import FullKRF.PicDeform

/-! # Parallel tangent endomorphisms from parallel bilinear tensors -/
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

open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open TensorNabla TensorNabla.Regularity TensorNabla.Iterated
local notation "Eₙ" => EuclideanSpace ℝ (Fin n)
omit [SigmaCompactSpace M]

structure ParallelEnd (G : SmoothRiemannianMetric Iₙ M) (J : TangentJ Iₙ M) : Prop where
  smooth : ∀ (Y : ∀ x : M, TangentSpace Iₙ x),
    ContMDiff Iₙ ((𝓡 n).prod 𝓘(ℝ, Eₙ)) ∞ (T% Y) →
    ContMDiff Iₙ ((𝓡 n).prod 𝓘(ℝ, Eₙ)) ∞ (T% (fun x => J x (Y x)))
  parallel : ∀ (Y : ∀ x : M, TangentSpace Iₙ x),
    ContMDiff Iₙ ((𝓡 n).prod 𝓘(ℝ, Eₙ)) ∞ (T% Y) → ∀ x u,
      (leviCivitaConnection G).toFun (fun y => J y (Y y)) x u =
        J x ((leviCivitaConnection G).toFun Y x u)

theorem parallel_end_of_tensor (B : Tensor0SField (I := Iₙ) (M := M) (n := ∞) 2)
    (hv : ∀ x u v, B x (vec2 u v) = G.inner x (J x u) v)
    (hp : ∀ x, metricNabla0S G B x = 0)
    (hs : ∀ (Y : ∀ x : M, TangentSpace Iₙ x),
      ContMDiff Iₙ ((𝓡 n).prod 𝓘(ℝ, Eₙ)) ∞ (T% Y) →
      ContMDiff Iₙ ((𝓡 n).prod 𝓘(ℝ, Eₙ)) ∞ (T% (fun x => J x (Y x)))) :
    ParallelEnd G J := by
  refine ⟨hs,?_⟩
  intro Y hY x u
  let Z : SmoothField Iₙ M := ⟨Y,hY⟩
  let W : SmoothField Iₙ M := ⟨fun y => J y (Y y),hs Y hY⟩
  obtain ⟨U,hU,_⟩ := exists_cov_zero_at (leviCivitaConnection G) x u
  subst u
  let w := (leviCivitaConnection G).toFun W x (U x) -
    J x ((leviCivitaConnection G).toFun Z x (U x))
  change _ = J x ((leviCivitaConnection G).toFun Z x (U x))
  apply sub_eq_zero.mp
  change w = 0
  by_contra hn
  obtain ⟨V,hV,_⟩ := exists_cov_zero_at (leviCivitaConnection G) x w
  have he : metricNabla0S G B x (Fin.cons (U x) (vec2 (Z x) (V x))) = 0 := by
    rw [hp]; rfl
  rw [metricNabla0S_apply,totalNabla0SFun_apply_section 2 (metricCov G) U,
    nabla0S_two_apply] at he
  simp only [hv] at he
  have hm := (leviCivitaConnection_isMetricCompatible G).mvfderiv_inner (U x)
    (W.contMDiff.mdifferentiable (by simp) x) (V.contMDiff.mdifferentiable (by simp) x)
  change mvfderiv Iₙ (fun p => G.inner p (W p) (V p)) x (U x) -
    G.inner x (J x (leviCivitaConnection G Z x (U x))) (V x) -
    G.inner x (W x) (leviCivitaConnection G V x (U x)) = 0 at he
  rw [hm] at he
  have hw := G.pos x w hn
  have hh : G.inner x w (V x) = 0 := by
    unfold w
    rw [map_sub,sub_apply]
    linarith only [he]
  rw [hV] at hh
  exact hw.ne' hh

theorem ParallelEnd.commute (h : ParallelEnd G J) (x : M) (u v z : TangentSpace Iₙ x) :
    riemannOp (leviCivitaConnection G) x u v (J x z) =
    J x (riemannOp (leviCivitaConnection G) x u v z) := by
  let D := leviCivitaConnection G
  have : CovariantDerivative.ContMDiffCovariantDerivative D ∞ :=
    leviCivitaConnection_contMDiffCovariantDerivative G
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := Iₙ) (F := Eₙ)
    (V := (TangentSpace Iₙ : M → Type _)) (n := (⊤ : ℕ∞)) x u
  obtain ⟨Y,hY⟩ := ContMDiffSection.exists_eq_at (I := Iₙ) (F := Eₙ)
    (V := (TangentSpace Iₙ : M → Type _)) (n := (⊤ : ℕ∞)) x v
  obtain ⟨Z,hZ⟩ := ContMDiffSection.exists_eq_at (I := Iₙ) (F := Eₙ)
    (V := (TangentSpace Iₙ : M → Type _)) (n := (⊤ : ℕ∞)) x z
  subst u; subst v; subst z
  change riemannOp D x (X x) (Y x) ((fun t => J t (Z t)) x) =
    J x (riemannOp D x (X x) (Y x) (Z x))
  rw [riemannOp_apply_smooth D X.contMDiff Y.contMDiff (h.smooth Z Z.contMDiff),
      riemannOp_apply_smooth D X.contMDiff Y.contMDiff Z.contMDiff,
      riemannSec_def, riemannSec_def]
  have commuteField (W : ∀ t : M, TangentSpace Iₙ t) :
      covApply D W (fun t => J t (Z t)) = fun t => J t (covApply D W Z t) :=
    funext fun t => h.parallel Z Z.contMDiff t (W t)
  rw [commuteField Y, commuteField X]
  have hYZ := covApply_contMDiff D Y.contMDiff Z.contMDiff
  have hXZ := covApply_contMDiff D X.contMDiff Z.contMDiff
  dsimp only [D] at *
  rw [h.parallel _ hYZ, h.parallel _ hXZ, h.parallel Z Z.contMDiff, map_sub, map_sub]


end Deform

end Isotropic

end Paper
end AncientKRF
end
