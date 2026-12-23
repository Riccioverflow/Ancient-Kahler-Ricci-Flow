import FullKRF.ChartLeaves
import FullKRF.LeafDifferential

/-! # The smooth parametrization of the full leaf in the original manifold -/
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

open DifferentialGeometry.Topology
variable {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] [T2Space N] {H : SmoothRiemannianMetric (𝓡 n) N}
    {x : M} {y : N} {ε a R S : ℝ} {m : ℕ} {A B : LeafProduct H}


variable {K : TangentJ (𝓡 n) N} 
omit [SigmaCompactSpace M] [T2Space M] [T2Space N]
open FormPower
namespace PointedComparison
variable (C : PointedComparison G x H y ε)


variable (P : LeafProduct H) (q : N) (hq : ∀ z, P.leaf q z ∈ C.V)

def sheetIn : P.X → C.U := fun z => C.φ.symm ⟨P.leaf q z,hq z⟩

def sheet : P.X → M := Subtype.val ∘ C.sheetIn P q hq

theorem sheetIn_smooth : ContMDiff (𝓡 P.d) (𝓡 n) ∞ (C.sheetIn P q hq) := by
  let f : P.X → C.V := fun z => ⟨P.leaf q z,hq z⟩
  have hf : ContMDiff (𝓡 P.d) (𝓡 n) ∞ f :=
    (ContMDiff.subtypeVal_comp_iff C.V f).mp (P.leaf_smooth q)
  exact C.φ.symm.contMDiff.comp hf

theorem sheet_smooth : ContMDiff (𝓡 P.d) (𝓡 n) ∞ (C.sheet P q hq) :=
  contMDiff_subtype_val.comp (C.sheetIn_smooth P q hq)

theorem sheet_model : Subtype.val ∘ (C.φ ∘ C.sheetIn P q hq) = ⇑(P.leaf q) := by
  funext z
  change (C.φ (C.φ.symm ⟨P.leaf q z,hq z⟩)).val = _
  rw [C.φ.apply_symm_apply]

theorem sheet_injective : Function.Injective (C.sheet P q hq) := by
  intro a b hab
  have he : C.sheetIn P q hq a = C.sheetIn P q hq b := Subtype.ext hab
  have hl : P.leaf q a = P.leaf q b := by
    rw [← C.sheet_model P q hq]
    exact congrArg (fun u => (C.φ u).val) he
  exact congrArg Prod.fst (P.e.injective
    (show P.e (a,(P.e.symm q).2) = P.e (b,(P.e.symm q).2) from hl))

theorem sheet_leafMap {U : Set N} (hu : U ⊆ C.V) (p : C.U)
    (hp : ∀ z, P.leaf (C.φ p).val z ∈ U) :
    C.sheet P (C.φ p).val (fun z => hu (hp z)) = Subtype.val ∘ C.leafMap P hu p hp := rfl

end PointedComparison

end Paper
end AncientKRF
end
