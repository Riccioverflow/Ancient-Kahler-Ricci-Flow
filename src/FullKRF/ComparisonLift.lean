import FullKRF.ComparisonCharts
import FullKRF.ChartCover
import FullKRF.LiftInjection

/-! # The comparison map lifts equivariantly and induces an injective homomorphism -/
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
universe u v
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {G : SmoothRiemannianMetric (𝓡 n) M}
    {κ : ℝ}
variable {N : Type v} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {P : RealPresentation G} {Q : RealPresentation H}
    {x : M} {y : N} {p : P.V} {q : Q.V} {ε r s : ℝ}
    {C : PointedComparison G x H y ε}


/-- The lift and the actual induced homomorphism, with the comparison
identity and equivariance on the whole source product. -/
structure ChartLift (C : PointedComparison G x H y ε)
    (P : RealPresentation G) (Q : RealPresentation H)
    (p : P.V) (q : Q.V) (r s : ℝ) where
  window : ChartWindow C (P.chart p r) (Q.chart q (100*s))
  map : ContinuousMap (P.box p r) (Q.box q (100*s))
  hom : P.Λ p →* Q.Λ q
  injective : Function.Injective map
  hom_injective : Function.Injective hom
  commutes : ∀ z, Q.projection (map z).val =
    (C.φ ⟨P.projection z.val,window.source (P.box_mem z)⟩).val
  equivariant : ∀ a : P.Λ p, ∀ z : P.box p r, ∀ w : P.box p r, w.val = a.val • z.val →
    (map w).val = (hom a).val • (map z).val

omit [T2Space M] [T2Space N] in
theorem ChartWindow.lift (hw : ChartWindow C (P.chart p r) (Q.chart q (100*s)))
    (h₁ : P.FundamentalChart p r) (h₂ : Q.FundamentalChart q s) :
    Nonempty (ChartLift C P Q p q r s) := by
  let X := P.box p r
  let Y := Q.box q (100*s)
  let : SimplyConnectedSpace X := P.box_simply p h₁.positive
  let : LocallyPathConnectedSpace X := P.box_local _ _
  let : SimplyConnectedSpace Y := Q.box_simply q (mul_pos (by norm_num) h₂.positive)
  let : LocallyPathConnectedSpace Y := Q.box_local _ _
  let := P.boxAction p r
  let := Q.boxAction q (100*s)
  have hp := h₁.cover_at (R := r) (by linarith [h₁.positive])
  have hq := h₂.cover_at (R := 100*s) le_rfl
  let ι : X → C.U := fun z => ⟨P.projection z.val,hw.source (P.box_mem z)⟩
  let f : X → Q.chart q (100*s) := fun z => ⟨(C.φ (ι z)).val,hw.maps (ι z) (P.box_mem z)⟩
  let j : Y → C.V := fun w => ⟨Q.projection w.val,hw.target (Q.box_mem w)⟩
  let g : Y → M := fun w => (C.φ.symm (j w)).val
  have hι : Continuous ι := (P.cover.continuous.comp continuous_subtype_val).subtype_mk _
  have hj : Continuous j := (Q.cover.continuous.comp continuous_subtype_val).subtype_mk _
  have hf : Continuous f :=
    (continuous_subtype_val.comp (C.φ.continuous.comp hι)).subtype_mk _
  have hg : Continuous g := continuous_subtype_val.comp (C.φ.symm.continuous.comp hj)
  have he (a : P.Λ p) (z : X) : f (a • z) = f z := by
    have ha : ι (a • z) = ι z := Subtype.ext (coveringDeckGroup_map a.val z.val)
    exact Subtype.ext (congrArg (fun w => (C.φ w).val) ha)
  have hinv (z : X) (w : Y) (heq : Q.boxMap q (100*s) w = f z) :
      g w = P.projection z.val := by
    have hjw : j w = C.φ (ι z) := Subtype.ext (congrArg (fun u : Q.chart q (100*s) => u.val) heq)
    unfold g
    rw [hjw,C.φ.symm_apply_apply]
  obtain ⟨z₀⟩ := (inferInstance : Nonempty X)
  obtain ⟨w₀,hw₀⟩ := hq.surjective (f z₀)
  obtain ⟨L,σ,_,hl,hi,hσ,ha⟩ := Atlas.lifted_injection hp hq P.cover
    (i := (Subtype.val : X → P.N.total P.m)) continuous_subtype_val Subtype.val_injective
    hf hg he hinv z₀ w₀ hw₀
  refine ⟨⟨hw,L,σ,hi,hσ,fun z => congrArg Subtype.val (congrFun hl z),?_⟩⟩
  intro a z w heq
  have hew : w = a • z := Subtype.ext heq
  exact (congrArg (fun b => (L b).val) hew).trans (congrArg Subtype.val (ha a z))

end Paper
end AncientKRF
end
