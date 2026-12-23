import KRFRank.IdentityVariation
import KRFRank.ReflectionVelocity
import KRFRank.FieldMotion

/-! # Point symmetries produce enough global holomorphic vector fields -/
noncomputable section
open Bundle Manifold Set Filter Function
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Geometry.Connection

namespace AncientKRF.Sphere.Dolbeault
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M}

local notation "En" => EuclideanSpace ℝ (Fin n)
local notation "I₁" => 𝓡 n
local notation "I₀" => ModelWithCorners.prod I₁ I₁
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

theorem symmetric_fields [NeZero n] (h : CompactHermitianSymmetric F J) :
    SpanningFields (F.S.metric 0) J := by
  obtain ⟨S,hs,hf,hi,hn,hj⟩ := reflection_family h
  intro x v
  obtain ⟨c,hc,hx,hv⟩ := reflection_path hs hf hn x v
  let f := fun t y => S (c t) (S x y)
  have hS (p : M) : ContMDiff I₁ I₁ ∞ (S p) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  have hd : IdentityPath I₁ f := by
    refine ⟨hs.comp ((hc.comp contMDiff_fst).prodMk ((hS x).comp contMDiff_snd)),?_⟩
    unfold f
    rw [hx]
    exact funext (hi x)
  refine ⟨hd.velocity,hd.holomorphic (h.2.2.1 0 le_rfl) ?_,hv⟩
  intro t y u
  change mfderiv I₁ I₁ (S (c t) ∘ S x) y (J y u) = J (S (c t) (S x y))
    (mfderiv I₁ I₁ (S (c t) ∘ S x) y u)
  rw [mfderiv_comp_apply y ((hS _).mdifferentiableAt (by decide))
    ((hS _).mdifferentiableAt (by decide)),hj,hj,
    mfderiv_comp_apply y ((hS _).mdifferentiableAt (by decide))
    ((hS _).mdifferentiableAt (by decide))]

theorem symmetric_dominated [NeZero n] (h : CompactHermitianSymmetric F J)
    (hc : ImmersedSphere J) : Backward.DominatedSphere J := by
  let : CompactSpace M := h.1
  exact (symmetric_fields h).dominated (h.2.2.1 0 le_rfl) hc


end AncientKRF.Sphere.Dolbeault
end
