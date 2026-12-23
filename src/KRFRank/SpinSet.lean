import KRFRank.TraceGap

/-! # Closed rotation constraints on the tangent bundle -/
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
open Factor
universe u
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {J : TangentJ (𝓡 n) M}

open Product
attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply



open Backward Symmetry TwoPlanes
open DifferentialGeometry.Geometry.Metric.RicciSoliton


open DifferentialGeometry.Geometry.Operator



open Soliton
variable {f : C^∞⟮𝓡 n,M;ℝ⟯}

namespace Soliton
local notation "Eu" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n



local notation "Rk" => Module.finrank ℝ Eu

local notation "TM" => TangentBundle I₁ M
local notation "Tw" => (TangentSpace I₁ : M → Type _)
local notation "VF" => Cₛ^∞⟮I₁; Eu, Tw⟯
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
open DifferentialGeometry.Geometry.Metric.TensorInner
open DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates
open DifferentialGeometry.Geometry.TensorField
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection.ParallelTransport
open DifferentialGeometry.Geometry.Geodesic.Equation
open TensorNabla TensorNabla.Regularity

variable {A : M ≃ₘ⟮𝓡 n,𝓡 n⟯ M} {θ σ a b t r : ℝ} {x p q : M}
    {u v : TangentSpace (𝓡 n) x} {hk : IsKahler G J} {h : StrictShrinker G J f}


def turns (J : TangentJ I₁ M) (A : M ≃ₘ⟮I₁,I₁⟯ M) (θ : ℝ) (x : M) (v : Tw x) : Prop :=
  (mfderiv I₁ I₁ A x v : Eu) =
    Real.cos θ • (v : Eu) + Real.sin θ • (J x v : Eu)

def readField (G : SmoothRiemannianMetric I₁ M) (X : VF) (p : TM) :=
  G.inner p.proj (X p.proj) p.2

theorem readField_continuous (G : SmoothRiemannianMetric I₁ M) (X : VF) :
    Continuous (readField G X) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  apply tautological_slot z (fun p => (G.inner p.proj (X p.proj)).toLinearMap)
  intro Y
  exact ((Metric.contMDiff_metric_inner G X Y).continuous.comp
    (FiberBundle.continuous_proj Eu (TangentSpace I₁))).continuousAt

theorem turns_iff (G : SmoothRiemannianMetric I₁ M) (hk : IsKahler G J)
    (hx : A x = x) :
    turns J A θ x v ↔ ∀ X : VF,
      readField G X (tangentMap I₁ I₁ A ⟨x,v⟩) =
      Real.cos θ * readField G X ⟨x,v⟩ - Real.sin θ * readField G (hk.rotate X) ⟨x,v⟩ := by
  have he (X : VF) :
      readField G X (tangentMap I₁ I₁ A ⟨x,v⟩) = G.inner x (X x) (mfderiv I₁ I₁ A x v : Eu) :=
    congrArg (fun y : M => G.inner y (X y) (mfderiv I₁ I₁ A x v : Eu)) hx
  have hh (X : VF) :
      Real.cos θ * readField G X ⟨x,v⟩ - Real.sin θ * readField G (hk.rotate X) ⟨x,v⟩ =
      G.inner x (X x) (Real.cos θ • v + Real.sin θ • J x v) := by
    change Real.cos θ * G.inner x (X x) v - Real.sin θ * G.inner x (J x (X x)) v = _
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,Harnack.kahler_skew hk]
    ring
  constructor
  · intro h X
    rw [he,hh]
    exact congrArg (G.inner x (X x)) h
  intro h
  change (mfderiv I₁ I₁ A x v : Tw x) = Real.cos θ • v + Real.sin θ • J x v
  apply inner_ext_at G x
  intro w
  obtain ⟨X,hX⟩ := ContMDiffSection.exists_eq_at (I := I₁) (F := Eu)
    (V := Tw) (n := (⊤ : ℕ∞)) x w
  subst w
  rw [G.symm,G.symm x _ (X x)]
  exact (he X).symm.trans ((h X).trans (hh X))

end Soliton
end AncientKRF
end
