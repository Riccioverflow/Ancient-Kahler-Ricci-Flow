import KRFSphere.ChartArea
import KRFSphere.DbarCharts
import KRFSurface.Parameter

/-! # Gluing the two affine charts in the area test -/
noncomputable section
open Bundle Manifold Filter Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.DifferentialForm (exteriorDerivative)

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {q : SmoothRiemannianMetric 𝓘(ℝ,E) M} {B : TangentJ 𝓘(ℝ,E) M}

local notation "I₀" => 𝓘(ℝ,ℂ)
local notation "I₁" => 𝓘(ℝ,E)


variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ,D) ∞ Y]
  [T2Space Y] [SigmaCompactSpace Y] {g : SmoothRiemannianMetric 𝓘(ℝ,D) Y}
  {U : TangentJ 𝓘(ℝ,D) Y}
local notation "I₂" => 𝓘(ℝ,D)


structure TwoCharts (U : TangentJ I₂ Y) where
  e : OnePoint ℂ ≃ₜ Y
  a : ℂ → Y
  b : ℂ → Y
  ha : Holomorphic U a
  hb : Holomorphic U b
  da : ∀ z, IsLocalDiffeomorphAt I₀ I₂ ∞ a z
  db : ∀ z, IsLocalDiffeomorphAt I₀ I₂ ∞ b z
  coe : ∀ z : ℂ, a z = e z
  pole : b 0 = e OnePoint.infty
  change : ∀ z, z ≠ 0 → b z = a (invChart z)

theorem twoCharts_at [CompleteSpace D] [SimplyConnectedSpace Y] (h : Curved g U)
    (hd : Module.finrank ℝ D = 2) (y : Y) : ∃ C : TwoCharts U, C.a 0 = y := by
  obtain ⟨e,h₀,ha,hc,hp⟩ := h.riemann_sphere_at hd y
  obtain ⟨b,hb,hb',hp',ht⟩ := hp.holomorphic h.kahler ha
  have hl (c : ℂ → Y) (h₁ : Holomorphic U c)
      (h₂ : ∀ z v : ℂ, v ≠ 0 → mfderiv I₀ I₂ c z v ≠ 0) (z : ℂ) :
      IsLocalDiffeomorphAt I₀ I₂ ∞ c z := by
    apply DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_injective_mfderiv
      h₁.smooth.contMDiffOn isOpen_univ (mem_univ z) (by simp [hd])
    exact (injective_iff_map_eq_zero _).mpr fun v hv => by
      by_contra hn
      exact h₂ z v hn hv
  exact ⟨⟨e,_,b,ha,hb,hl _ ha hc.nonzero,hl _ hb hb',fun _ => rfl,hp',ht⟩,h₀⟩

theorem twoCharts [CompleteSpace D] [SimplyConnectedSpace Y] (h : Curved g U)
    (hd : Module.finrank ℝ D = 2) : Nonempty (TwoCharts U) := by
  obtain ⟨C,_⟩ := twoCharts_at h hd (Classical.arbitrary Y)
  exact ⟨C⟩

theorem Exact.no_atlas [CompactSpace Y] [NeZero (Module.finrank ℝ D)]
    (h : Exact q B) (hk : IsKahler g U) (C : TwoCharts U) (u v : ℂ → M)
    (he : ∀ w, w ≠ 0 → v w = u (invChart w))
    (hu : ∀ z, ‖z‖ ≤ 4 → ContMDiffAt I₀ I₁ ∞ u z ∧ PositiveAt q B u z)
    (hv : ∀ z, ‖z‖ ≤ 4 → ContMDiffAt I₀ I₁ ∞ v z ∧ PositiveAt q B v z) : False := by
  let : Nonempty Y := ⟨C.b 0⟩
  let f₀ : OnePoint ℂ → M := OnePoint.rec (C := fun _ => M) (v 0) u
  let f := f₀ ∘ C.e.symm
  have fa : f ∘ C.a = u := by
    funext z
    simp only [f,Function.comp_apply,C.coe,Homeomorph.symm_apply_apply]
    rfl
  have fb : f ∘ C.b = v := by
    funext w
    by_cases hw : w = 0
    · simp only [hw,f,Function.comp_apply,C.pole,Homeomorph.symm_apply_apply]
      rfl
    rw [Function.comp_apply,C.change w hw,he w hw]
    exact congrFun fa _
  apply h.no_charts hk f
  intro x
  obtain ⟨p,rfl⟩ := C.e.surjective x
  induction p using OnePoint.rec with
  | infty =>
    refine ⟨C.b,0,C.pole,C.hb,C.db 0,?_⟩
    rw [fb]
    exact hv 0 (by simp)
  | coe z =>
    by_cases hz : ‖z‖ ≤ 4
    · refine ⟨C.a,z,C.coe z,C.ha,C.da z,?_⟩
      rw [fa]
      exact hu z hz
    obtain ⟨hn,_,hi,_⟩ := recip_basic (x:=z) (by linarith)
    refine ⟨C.b,invChart z,?_,C.hb,C.db _,?_⟩
    · rw [C.change _ (invChart_ne hn),invChart_invChart hn,C.coe]
    rw [fb]
    exact hv _ hi

end AncientKRF.Sphere.Dolbeault
end
