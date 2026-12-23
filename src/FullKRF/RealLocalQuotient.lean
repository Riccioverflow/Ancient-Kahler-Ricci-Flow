import FullKRF.FundamentalAtlas

/-! # Quotient coverings on the expanded fundamental charts -/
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

namespace Atlas

variable {X Y A : Type*} [Group A] [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction A X] {f : X → Y} {W : Set X} {U : Set Y} {H : Subgroup A}

@[instance_reducible] def restricted (h : ∀ a : H, ∀ x ∈ W, a.val • x ∈ W) : MulAction H W where
  smul a x := ⟨a.val • x.val,h a _ x.property⟩
  one_smul x := Subtype.ext (one_smul A x.val)
  mul_smul a b x := Subtype.ext (mul_smul a.val b.val x.val)

theorem local_quotient (hq : IsQuotientCoveringMap f A) (hw : IsOpen W) (hu : f '' W = U)
    (hs : ∀ a : H, ∀ x ∈ W, a.val • x ∈ W)
    (he : ∀ x y, x ∈ W → y ∈ W → (f x = f y ↔ ∃ a : H, a.val • y = x)) :
    letI := restricted hs
    ∃ q : W → U, (∀ x, (q x).val = f x.val) ∧ IsQuotientCoveringMap q H := by
  let := restricted hs
  have hm : ∀ x ∈ W, f x ∈ U := by
    intro x hx
    rw [← hu]
    exact mem_image_of_mem f hx
  let q : W → U := Subtype.map f hm
  have ho : IsOpenMap q := hq.isCoveringMap.isOpenMap.subtype_map hw hm
  have hc : Continuous q := hq.isCoveringMap.continuous.subtype_map hm
  have hr : Function.Surjective q := by
    intro y
    obtain ⟨x,hx,h⟩ := (show y.val ∈ f '' W by rw [hu]; exact y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext h⟩
  refine ⟨q,fun _ => rfl,?_⟩
  refine { toIsQuotientMap := ho.isQuotientMap hc hr
           continuous_const_smul := ?_
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro a
    exact ((hq.continuous_const_smul a.val).comp continuous_subtype_val).subtype_mk
      (fun x => hs _ _ x.property)
  · intro x y
    constructor
    · intro h
      obtain ⟨a,ha⟩ := (he x.val y.val x.property y.property).mp (congrArg Subtype.val h)
      exact ⟨a,Subtype.ext ha⟩
    rintro ⟨a,ha⟩
    exact Subtype.ext ((he x.val y.val x.property y.property).mpr
      ⟨a,congrArg Subtype.val ha⟩)
  intro x
  obtain ⟨S,hS,hdis⟩ := hq.disjoint x.val
  refine ⟨Subtype.val ⁻¹' S,continuous_subtype_val.continuousAt hS,?_⟩
  rintro a ⟨_,⟨y,hy,rfl⟩,ha⟩
  exact Subtype.ext (hdis a.val ⟨a.val • y.val,⟨y.val,hy,rfl⟩,ha⟩)

end Atlas

namespace RealPresentation
omit [SigmaCompactSpace M] [T2Space M]
variable {P : RealPresentation G} {p : P.V} {r : ℝ}

theorem FundamentalChart.quotient_cover (h : P.FundamentalChart p r) :
    let W : Set (P.N.total P.m) := Prod.snd ⁻¹' Metric.ball p (100*r)
    letI := Atlas.restricted (W := W) (H := P.Λ p) h.stable
    ∃ q : W → P.chart p (100*r), (∀ x, (q x).val = P.projection x.val) ∧
      IsQuotientCoveringMap q (P.Λ p) :=
  Atlas.local_quotient P.quotient_map (Metric.isOpen_ball.preimage continuous_snd)
    h.total_image h.stable h.quotient

end RealPresentation

end Paper
end AncientKRF
end
