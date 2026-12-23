import KRFRank.GradientDerivative

/-! # Exact gradient coordinates at an isolated critical point -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

namespace AncientKRF.Soliton
open EntropyRigidity TwoPlanes

local notation "Eu" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓡 4

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric (𝓡 4) M} {J : TangentJ (𝓡 4) M}
  {f : C^∞⟮𝓡 4,M;ℝ⟯} {p : M} {a b : ℝ}
  {e : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) p)}

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {D : PartialDiffeomorph (𝓡 4) (𝓡 4) (EuclideanSpace ℝ (Fin 4)) M ∞}

structure GradientChart (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄,M;ℝ⟯)
    (p : M) (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p)) (a b : ℝ)
    (D : PartialDiffeomorph I₄ I₄ Eu M ∞) : Prop where
  zero : (0 : Eu) ∈ D.source
  center : D 0 = p
  square : ∀ᶠ z in 𝓝 (0 : Eu), gradSq g f (D z) = ‖z‖^2
  deriv : ∀ i, (mfderiv I₄ I₄ D 0 (rate a b i • EuclideanSpace.single i (1:ℝ)) : Eu) = (e i : Eu)

theorem WeightFrame.gradient_chart (hw : WeightFrame g p e a b) (hs : gradientRicciSoliton g f 1)
    (hp : gradFun g f p = 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ D, GradientChart g f p e a b D := by
  obtain ⟨U,Z,h⟩ := hw.adapted
  have hi := h.components_local hw hs hp ha hb
  let D := hi.localInverse
  have hz := components_zero Z hp
  have h₀ : (0 : Eu) ∈ D.source := hz ▸ hi.localInverse_mem_source
  have hc : D 0 = p := (congrArg D hz.symm).trans (hi.localInverse_left_inv hi.localInverse_mem_target)
  refine ⟨D,h₀,hc,?_,?_⟩
  · have ht : Tendsto D (𝓝 (0:Eu)) (𝓝 p) := by
      have hl := (D.contMDiffOn_toFun.contMDiffAt (D.open_source.mem_nhds h₀)).continuousAt.tendsto
      rw [hc] at hl
      exact hl
    filter_upwards [ht (h.opened.mem_nhds h.point),D.open_source.mem_nhds h₀] with z hu hz'
    have he : components g f Z (D z) = z := hi.localInverse_right_inv hz'
    rw [← h.square f hu,he]
  intro i
  have hd := ((h.components_smooth f).contMDiffAt
    (h.opened.mem_nhds h.point)).mdifferentiableAt (by simp)
  have h₁ := mfderiv_comp p (hi.mdifferentiableAt_localInverse (by simp)) hd
  rw [hi.localInverse_eventuallyEq_left.mfderiv_eq,mfderiv_id] at h₁
  let L (x : Eu) : Eu →L[ℝ] Eu := mfderiv I₄ I₄ D x
  have he : L (components g f Z p) (mfderiv I₄ I₄ (components g f Z) p (e i)) = (e i : Eu) :=
    (congrArg (fun A => A (e i)) h₁.symm)
  have hd' := h.eigen_derivative hw hs hp i
  exact (congrArg₂ (fun z v => L z v) hz.symm hd'.symm).trans he

end AncientKRF.Soliton
end
