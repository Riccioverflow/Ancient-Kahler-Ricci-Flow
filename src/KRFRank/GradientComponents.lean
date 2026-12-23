import KRFRank.AdaptedFrame

/-! # Gradient components as a local map to Euclidean space -/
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
variable {U : Set M} {Z : Fin 4 → ∀ x : M, TangentSpace (𝓡 4) x}

def components (g : SmoothRiemannianMetric I₄ M) (f : C^∞⟮I₄,M;ℝ⟯)
    (Z : Fin 4 → ∀ x : M, TangentSpace I₄ x) (x : M) : Eu :=
  WithLp.toLp 2 (fun i => g.inner x (gradFun g f x) (Z i x))

omit [T2Space M] in
theorem AdaptedFrame.square (h : AdaptedFrame g p e U Z) (f : C^∞⟮I₄,M;ℝ⟯)
    {x : M} (hx : x ∈ U) : ‖components g f Z x‖^2 = gradSq g f x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact h.expansion x hx (gradFun g f x)

omit [T2Space M] in
theorem AdaptedFrame.components_smooth (h : AdaptedFrame g p e U Z)
    (f : C^∞⟮I₄,M;ℝ⟯) : ContMDiffOn I₄ I₄ ∞ (components g f Z) U := by
  let L : (Fin 4 → ℝ) ≃L[ℝ] Eu :=
    (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm.toContinuousLinearEquiv
  let K (x : M) (i : Fin 4) := g.inner x (gradFun g f x) (Z i x)
  have hs : ContMDiffOn I₄ 𝓘(ℝ, Fin 4 → ℝ) ∞ K U := by
    refine contMDiffOn_pi_module_iff.mpr ?_
    intro i x hx
    have ht : ContMDiffAt I₄ ((I₄).prod 𝓘(ℝ,ℝ)) ∞
        (fun y => TotalSpace.mk' ℝ (E := fun _ : M => ℝ) y (K y i)) x :=
      ContMDiffAt.clm_bundle_apply₂ (E₁ := TangentSpace I₄) (E₂ := TangentSpace I₄)
        (E₃ := fun _ : M => ℝ) (b := id) (ψ := fun y => g.inner y)
        (v := fun y => gradFun g f y) (w := Z i)
        (g.contMDiff x) (gradientFun_smooth g f.contMDiff x)
        ((h.smooth i).contMDiffAt (h.opened.mem_nhds hx))
    exact (contMDiffAt_totalSpace_iff.mp ht).2.contMDiffWithinAt
  exact L.contDiff.contMDiff.comp_contMDiffOn hs

omit [T2Space M] in
theorem components_zero (Z : Fin 4 → ∀ x : M, TangentSpace I₄ x)
    (hp : gradFun g f p = 0) : components g f Z p = 0 := by
  ext i
  change g.inner p (gradFun g f p) (Z i p) = 0
  rw [hp,map_zero]
  rfl

theorem AdaptedFrame.component_deriv (h : AdaptedFrame g p e U Z)
    (hp : gradFun g f p = 0) (v : TangentSpace I₄ p) (i : Fin 4) :
    (EuclideanSpace.proj i : Eu →L[ℝ] ℝ) (mfderiv I₄ I₄ (components g f Z) p v) = hessFun g f p v (e i) := by
  let L : Eu →L[ℝ] ℝ := EuclideanSpace.proj i
  have hd := ((h.components_smooth f).contMDiffAt
    (h.opened.mem_nhds h.point)).mdifferentiableAt (by simp)
  have hl : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) L (components g f Z p) := L.differentiable.mdifferentiable _
  have hc := mfderiv_comp p hl hd
  rw [mfderiv_eq_fderiv,L.fderiv] at hc
  have he := (leviCivitaConnection_isMetricCompatible g).mvfderiv_inner v
    ((gradientFun_smooth g f.contMDiff).mdifferentiableAt (by simp) (x := p))
    (((h.smooth i).contMDiffAt (h.opened.mem_nhds h.point)).mdifferentiableAt (by simp))
  have hp' : gradientFun g f p = 0 := hp
  rw [h.atCenter,hp',map_zero] at he
  change (mfderiv I₄ 𝓘(ℝ,ℝ) (L ∘ components g f Z) p v : ℝ) = _ at he
  rw [hc] at he
  rw [hessFun_eq_cov_grad g f.contMDiff]
  exact (show (EuclideanSpace.proj i : Eu →L[ℝ] ℝ) (mfderiv I₄ I₄ (components g f Z) p v) =
    g.inner p (leviCivitaConnection g (fun y => gradFun g f y) p v) (e i) + 0 from he).trans
      (add_zero _)

end AncientKRF.Soliton
end
