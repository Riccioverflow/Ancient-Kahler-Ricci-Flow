import KRFSphere.TamingLimit
import KRFSphere.ChartArea

/-! # Area of graphs in a local model for the target manifold -/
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

def form (q : SmoothRiemannianMetric I₁ M) (S : StructureMap F) (Φ : Space F → M) :
    Pairing F := fun r v w =>
  q.inner (Φ r) (mfderiv I₃ I₁ Φ r (S r v)) (mfderiv I₃ I₁ Φ r w)

structure TubeMap (B : TangentJ I₁ M) (S : StructureMap F) (Φ : Space F → M) : Prop where
  smooth : ContMDiffOn I₃ I₁ ∞ Φ (tube F)
  coeff : ContDiffOn ℝ ∞ S (tube F)
  inj : ∀ r ∈ tube F, Function.Injective (mfderiv I₃ I₁ Φ r)
  intertwines : ∀ r ∈ tube F, ∀ v, mfderiv I₃ I₁ Φ r (S r v) = B (Φ r) (mfderiv I₃ I₁ Φ r v)

theorem TubeMap.continuous (h : TubeMap B S Φ) (q : SmoothRiemannianMetric I₁ M) :
    ∀ x ∈ box F, ContinuousAt (area (form q S Φ)) x := by
  intro x hx
  have hb : base x ∈ tube F := maps_base
    ⟨mem_univ _,closedBall_subset_ball (by norm_num : (1:ℝ) < 2) hx.2⟩
  have hd := h.smooth.contMDiffAt (open_tube.mem_nhds hb)
  have hc : ContMDiffAt I₄ I₁ ∞ (fun a => Φ (base a)) x :=
    hd.comp x base_smooth.contDiffAt.contMDiffAt
  have hw (W : ℂ × Jet F → Space F) (hW : ContDiffAt ℝ ∞ W x) :
      ContMDiffAt I₄ (I₁).tangent ∞ (fun a =>
        (⟨Φ (base a),mfderiv I₃ I₁ Φ (base a) (W a)⟩ : TangentBundle I₁ M)) x := by
    have ht : ContMDiffAt I₄ (I₃).tangent ∞
        (fun a => (⟨base a,W a⟩ : TangentBundle I₃ (Space F))) x :=
      (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := I₃)).contMDiffAt.comp x
        (base_smooth.contDiffAt.prodMk hW).contMDiffAt
    exact (ContMDiffAt.contMDiffAt_tangentMap
      (X := (⟨base x,W x⟩ : TangentBundle I₃ (Space F))) hd (m:=∞) (by simp)).comp x ht
  have hl (c : ℂ) : ContDiffAt ℝ ∞ (fun a : ℂ × Jet F => liftGraph a.2.2 c) x :=
    contDiffAt_const.prodMk (part_smooth.contDiffAt.clm_apply contDiffAt_const)
  have ha := hw _ (((h.coeff.contDiffAt (open_tube.mem_nhds hb)).comp x
    base_smooth.contDiffAt).clm_apply (hl 1))
  have hb' := hw _ (hl Complex.I)
  have hq := q.contMDiff.contMDiffAt.comp x hc
  exact (contMDiffAt_totalSpace_iff.mp (hq.clm_bundle_apply₂ (E₃ := Bundle.Trivial M ℝ) (F₃ := ℝ)
    (ψ := fun a => q.inner (Φ (base a))) ha hb')).2.continuousAt

theorem TubeMap.taming (h : TubeMap B S Φ) (he : Exact q B)
    (hj : ∀ x v, B x (B x v) = -v) : Taming S (form q S Φ) := by
  have ht (z : ℂ) (y : F) (hy : ‖y‖ ≤ 1) : (z,y) ∈ tube F :=
    ⟨mem_univ _,mem_ball_zero_iff.mpr (hy.trans_lt (by norm_num))⟩
  refine ⟨h.continuous q,?_,?_,?_⟩
  · intro z y _ _ v
    exact ⟨(q.inner (Φ (z,y)) (mfderiv I₃ I₁ Φ (z,y) (S (z,y) v))).toLinearMap.comp
      (mfderiv I₃ I₁ Φ (z,y)).toLinearMap,fun _ => rfl⟩
  · intro z y _ hy v
    unfold form
    rw [h.intertwines _ (ht z y hy),he.diagonal]
  · intro z y _ hy v hv
    apply q.pos
    rw [h.intertwines _ (ht z y hy)]
    intro hz
    have hz' := hj (Φ (z,y)) (mfderiv I₃ I₁ Φ (z,y) v)
    rw [hz,map_zero,eq_neg_iff_add_eq_zero,zero_add] at hz'
    exact hv (h.inj _ (ht z y hy) (hz'.trans (map_zero _).symm))

end AncientKRF.Sphere.Dolbeault
end
