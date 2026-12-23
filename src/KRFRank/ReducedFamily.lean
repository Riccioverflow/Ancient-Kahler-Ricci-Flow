import KRFRank.ReducedFrame

/-! # Orthonormalizing a strictly negative space and taking a uniform margin -/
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
variable {J : TangentJ (𝓡 n) M}

open TwoPlanes DifferentialGeometry.Geometry.Operator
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


variable {ι : Type} [Fintype ι] [DecidableEq ι] {δ : ℝ}
  {e : ι → TangentSpace (𝓡 n) x}


open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.Geometry.TensorField.Coordinates
variable {γ : ℝ → M} {U W : ∀ s, TangentSpace (𝓡 n) (γ s)}
    {L : ι → ∀ s, TangentSpace (𝓡 n) (γ s)}
local notation "Vγ" => velocity (I := I₁) γ
variable {k : ℝ}

omit [T2Space M] in
theorem reduced_family {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hx : x ∈ fixedComponent A p) (F : E →ₗ[ℝ] Tw x)
    (hf : ∀ z, F z ∈ returnSpace A x)
    (hn : ∀ z, z ≠ 0 → reducedMargin G f b δ x (F z) < 0) :
    ∃ d : Fin (Module.finrank ℝ E) → Tw x, ReducedFrame G f A p b δ x d ∧
      ∀ c, ‖c‖ = 1 → reducedMargin G f b δ x (combination d c) < 0 := by
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro z hz
    by_contra hne
    have h := hn z hne
    simp [hz,reducedMargin,reducedHess] at h
  obtain ⟨w,hw⟩ := orthogonal_family G F hi
  let d := fun i => F (w i)
  have hl (c : Fin (Module.finrank ℝ E) → ℝ) (hc : ‖c‖ = 1) : reducedMargin G f b δ x (combination d c) < 0 := by
    let z := ∑ i, c i • w i
    have hh : combination d c = F z := by simp only [d,z,combination,map_sum,map_smul]
    rw [hh]
    apply hn
    intro h
    have hz : combination d c = 0 := by rw [hh,h,map_zero]
    have he (i) : G.inner x (d i) (combination d c) = c i := combination_coeff hw c i
    have h₀ : c = 0 := funext fun i => (he i).symm.trans (by rw [hz,map_zero]; rfl)
    simp [h₀] at hc
  exact ⟨d,⟨hx,fun i => hf (w i),hw,fun c hc => (hl c hc).le⟩,hl⟩

omit [T2Space M] in
theorem ReducedFrame.strengthen (H : ReducedFrame G f A p b δ x e)
    (hn : ∀ c, ‖c‖ = 1 → reducedMargin G f b δ x (combination e c) < 0) :
    ∃ ε > δ, ReducedFrame G f A p b ε x e := by
  have hk : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere _ _
  have ht : Continuous (fun z : ℝ × (ι → ℝ) =>
      reducedMargin G f b z.1 x (combination e z.2)) := by
    simp only [reducedMargin,reducedHess,← frameHess_quad,combination_inner H.orth,
      frameQuad_apply]
    simp only [combination,map_sum,map_smul,smul_eq_mul]
    fun_prop
  have he : ∀ᶠ s in 𝓝 δ, ∀ c ∈ Metric.sphere (0 : ι → ℝ) 1,
      reducedMargin G f b s x (combination e c) < 0 := by
    apply hk.eventually_forall_of_forall_eventually
      (P := fun s c => reducedMargin G f b s x (combination e c) < 0)
    intro c hc
    exact (ht.continuousAt (x := (δ,c))).eventually (gt_mem_nhds (hn c (by simpa using hc)))
  obtain ⟨ε,hε,hl⟩ := ((he.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi δ))).exists
  exact ⟨ε,hl,H.mem,H.fixed,H.orth,fun c hc => (hε c (by simpa using hc)).le⟩

end Soliton
end AncientKRF
end
