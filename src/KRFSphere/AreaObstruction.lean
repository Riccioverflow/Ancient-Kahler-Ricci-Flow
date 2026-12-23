import KRFSphere.AreaAtlas
import KRFSphere.MapArea

/-! # Tamed sphere graphs obstruct exact forms without an ellipticity bound -/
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


open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {S : StructureMap F} {Φ : Space F → M}
local notation "I₃" => 𝓘(ℝ,Space F)
local notation "I₄" => 𝓘(ℝ,ℂ × Jet F)

theorem mem_tube (z : ℂ) {y : F} (hy : ‖y‖ ≤ 1) : (z,y) ∈ tube F :=
  ⟨mem_univ _,mem_ball_zero_iff.mpr (hy.trans_lt (by norm_num))⟩

theorem TubeMap.graph (h : TubeMap B S Φ) {f : ℂ → F}
    (hf : ContDiff ℝ ∞ f) (hb : JetBound f 1) (z : ℂ)
    (hp : 0 < area (form q S Φ) (input f z)) :
    ContMDiffAt I₀ I₁ ∞ (fun w => Φ (w,f w)) z ∧
      PositiveAt q B (fun w => Φ (w,f w)) z := by
  let j := fun w => (w,f w)
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk hf
  have ht := mem_tube z ((norm_fst_le (jet f z)).trans (hb.1 z))
  have hd : ContMDiffAt I₃ I₁ ∞ Φ (j z) := h.smooth.contMDiffAt (open_tube.mem_nhds ht)
  refine ⟨hd.comp z hj.contMDiff.contMDiffAt,?_⟩
  have hm : HasFDerivAt j (liftGraph (fderiv ℝ f z)) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hf.differentiable (by decide) z).hasFDerivAt
  have he (v : ℂ) : mfderiv I₀ I₁ (Φ ∘ j) z v =
      mfderiv I₃ I₁ Φ (j z) (liftGraph (fderiv ℝ f z) v) := by
    rw [mfderiv_comp_apply z (hd.mdifferentiableAt (by decide))
      hm.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hm.fderiv]
    rfl
  change 0 < q.inner (Φ (j z)) (B (Φ (j z)) (mfderiv I₀ I₁ (Φ ∘ j) z (1:ℂ)))
    (mfderiv I₀ I₁ (Φ ∘ j) z Complex.I)
  rw [he,he,← h.intertwines (j z) ht]
  exact hp

omit [IsManifold I₁ ∞ M] in
theorem TubeMap.square (h : TubeMap B S Φ) (hj : ∀ x v, B x (B x v) = -v)
    (z : ℂ) (y : F) (_ : ‖z‖ ≤ 4) (hy : ‖y‖ ≤ 1) (a : Space F) :
    S (z,y) (S (z,y) a) = -a := by
  have ht := mem_tube z hy
  apply h.inj (z,y) ht
  rw [h.intertwines _ ht,h.intertwines _ ht,hj,map_neg]

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace D Y] [IsManifold 𝓘(ℝ,D) ∞ Y]
  [T2Space Y] [SigmaCompactSpace Y] {g : SmoothRiemannianMetric 𝓘(ℝ,D) Y}
  {U : TangentJ 𝓘(ℝ,D) Y}
local notation "I₂" => 𝓘(ℝ,D)


theorem Exact.no_tamed_tube [CompactSpace Y] [NeZero (Module.finrank ℝ D)] [CompleteSpace F]
    (h : Exact q B) (hj : ∀ x v, B x (B x v) = -v)
    (hk : IsKahler g U) (C : TwoCharts U) {S' : StructureMap F} {Φ' : Space F → M}
    (h₁ : TubeMap B S Φ) (h₂ : TubeMap B S' Φ')
    (h₃ : ∀ z, z ≠ 0 → ∀ y : F, ‖y‖ ≤ 1 → Φ' (z,y) = Φ (invChart z,y))
    (hn : Patch S) (hs : Patch S') (ho : Overlap S S') : False := by
  obtain ⟨X,hx,hy⟩ := tamed_graph hn hs ho (h₁.taming h hj) (h₂.taming h hj)
  refine h.no_atlas hk C (fun z => Φ (z,X.u z)) (fun z => Φ' (z,X.v z)) ?_
    (fun z hz => h₁.graph X.hu X.bu z (hx z hz)) (fun z hz => h₂.graph X.hv X.bv z (hy z hz))
  intro w hw
  rw [h₃ w hw (X.v w) ((norm_fst_le (jet X.v w)).trans (X.bv.1 w)),X.hm w hw,one_smul]

end AncientKRF.Sphere.Dolbeault
end
