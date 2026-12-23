import KRFSphere.FrameRegular
import KRFSphere.AreaObstruction

/-! # Passing from convergence maps to graph coordinates -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Calculus.MapConvergence

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : TangentJ 𝓘(ℝ,E) M} {V : ℕ → TangentJ 𝓘(ℝ,E) M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
local notation "I₁" => 𝓘(ℝ,E)
local notation "I₃" => 𝓘(ℝ,Space F)
variable {A A' : Space F → M}
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {X : Type*} [TopologicalSpace X] [ChartedSpace Z X] [IsManifold 𝓘(ℝ,Z) ∞ X]
  {B : TangentJ 𝓘(ℝ,Z) X} {q : SmoothRiemannianMetric 𝓘(ℝ,Z) X}
local notation "I₅" => 𝓘(ℝ,Z)

def Compared (V : ℕ → TangentJ I₁ M) (B : TangentJ I₅ X)
    (L : ℕ → PartialDiffeomorph I₁ I₅ M X ∞) : Prop :=
  ∀ K : Set M, IsCompact K → ∀ᶠ i in atTop, K ⊆ (L i).source ∧ ∀ x ∈ K,
    ∀ v, mfderiv I₁ I₅ (L i) x (V i x v) = B (L i x) (mfderiv I₁ I₅ (L i) x v)

structure ProductChart (J : TangentJ I₁ M) (A : Space F → M) : Prop where
  regular : ∀ y, IsLocalDiffeomorphAt I₃ I₁ ∞ A y
  holomorphic : ∀ x v, mfderiv I₃ I₁ A x (standard v) = J (A x) (mfderiv I₃ I₁ A x v)
  bounded : ∃ K : Set M, IsCompact K ∧ MapsTo A (tube F) K

omit [IsManifold I₁ ∞ M] in
theorem ProductChart.read (h : ProductChart J A) : readJ A J = fun _ => standard := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  apply ((h.regular x).mfderivToContinuousLinearEquiv (by decide)).injective
  exact (readJ_apply (h.regular x) J v).trans (h.holomorphic x v).symm

variable [FiniteDimensional ℝ F]

theorem ProductChart.limit (h : ProductChart J A) (hv : Parallel.SmoothCharts V J) :
    MapCInfConvergenceOnCompacts (tube F) (fun i => readJ A (V i)) (fun _ => standard) := by
  rw [← h.read]
  exact readJ_convergence hv h.regular _

omit [IsManifold I₅ ∞ X] in
theorem ProductChart.tubes {seq : ℕ → PartialDiffeomorph I₁ I₅ M X ∞}
    (h : ProductChart J A) (hv : Parallel.SmoothCharts V J)
    (hl : Compared V B seq) :
    ∀ᶠ i : ℕ in atTop, TubeMap B (readJ A (V i)) (fun x => seq i (A x)) := by
  obtain ⟨K,hk,hm⟩ := h.bounded
  filter_upwards [hl K hk,readJ_smooth hv h.regular hk hm] with i hi hs
  have hd (x) (hx : x ∈ tube F) :=
    PartialDiffeomorph.isLocalDiffeomorphAt I₁ I₅ ∞ (seq i) (hi.1 (hm hx))
  have hc (x) (hx : x ∈ tube F) := mfderiv_comp_apply x
    ((hd x hx).contMDiffAt.mdifferentiableAt (by decide))
    ((h.regular x).contMDiffAt.mdifferentiableAt (by decide))
  change TubeMap B (readJ A (V i)) ((seq i) ∘ A)
  refine ⟨fun x hx => ((hd x hx).contMDiffAt.comp x
    (h.regular x).contMDiffAt).contMDiffWithinAt,hs,?_,?_⟩
  · intro x hx v w he
    rw [hc x hx,hc x hx] at he
    exact ((h.regular x).mfderivToContinuousLinearEquiv (by decide)).injective
      (((hd x hx).mfderivToContinuousLinearEquiv (by decide)).injective he)
  intro x hx v
  rw [hc x hx,hc x hx,readJ_apply (h.regular x),hi.2 _ (hm hx)]
  rfl

end AncientKRF.Sphere.Dolbeault
end
