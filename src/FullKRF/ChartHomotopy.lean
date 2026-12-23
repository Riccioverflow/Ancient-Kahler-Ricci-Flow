import FullKRF.ShortBridge
import FullKRF.SheetMotion

/-! # Transporting the short homotopy through a comparison chart -/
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
omit [SigmaCompactSpace M]
open FormPower
variable {l : ℕ} {L : TangentJ (𝓡 B.d) B.X}

variable {d : ℕ} {Y : Type u} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    {r : ℝ} {f g : Y → M}
open ShortArc


def SmoothJoin (n d : ℕ) {M Y : Type u} [TopologicalSpace M] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) Y]
    (f g : Y → M) : Prop :=
  ∃ A : ℝ × Y → M, ContMDiff ((𝓘(ℝ)).prod (𝓡 d)) (𝓡 n) ∞ A ∧
    (∀ z, A (0,z) = f z) ∧ (∀ z, A (1,z) = g z)

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
theorem SmoothJoin.homotopic (h : SmoothJoin n d f g) (hf : Continuous f) (hg : Continuous g) :
    ContinuousMap.Homotopic (⟨f,hf⟩ : ContinuousMap Y M) ⟨g,hg⟩ := by
  obtain ⟨A,hA,h₀,h₁⟩ := h
  exact ⟨{
    toFun := fun z => A (z.1.val,z.2)
    continuous_toFun := hA.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := h₀
    map_one_left := h₁ }⟩

theorem SmoothJoin.period_eq [IsManifold (𝓡 d) ∞ Y] [T2Space Y] [CompactSpace Y]
    {P : SmoothRiemannianMetric (𝓡 d) Y} {I : TangentJ (𝓡 d) Y}
    (h : SmoothJoin n d f g) (hk : IsKahler P I) (hd : 2*l = d) (k : IsKahler G J) :
    period hk hd G J f = period hk hd G J g := by
  obtain ⟨A,hA,h₀,h₁⟩ := h
  simpa only [h₀,h₁] using period_homotopy hk hd k hA 0 1

omit [T2Space M] in
theorem PointedComparison.short_join (C : PointedComparison G x H y ε) (D : NormalData H r)
    (hf : ContMDiff (𝓡 d) (𝓡 n) ∞ f) (hg : ContMDiff (𝓡 d) (𝓡 n) ∞ g)
    (hfu : ∀ z, f z ∈ C.U) (hgu : ∀ z, g z ∈ C.U)
    (hd : ∀ z, (C.φ ⟨f z,hfu z⟩).val ∈ riemannianBallOf H (C.φ ⟨g z,hgu z⟩).val r)
    (hb : ∀ z, riemannianBallOf H (C.φ ⟨g z,hgu z⟩).val r ⊆ C.V) :
    SmoothJoin n d g f := by
  let F : Y → C.U := fun z => ⟨f z,hfu z⟩
  let G₁ : Y → C.U := fun z => ⟨g z,hgu z⟩
  have hsF : ContMDiff (𝓡 d) (𝓡 n) ∞ (Subtype.val ∘ C.φ ∘ F) :=
    contMDiff_subtype_val.comp (C.φ.contMDiff.comp ((ContMDiff.subtypeVal_comp_iff C.U F).mp hf))
  have hsG : ContMDiff (𝓡 d) (𝓡 n) ∞ (Subtype.val ∘ C.φ ∘ G₁) :=
    contMDiff_subtype_val.comp (C.φ.contMDiff.comp ((ContMDiff.subtypeVal_comp_iff C.U G₁).mp hg))
  let A : ℝ × Y → C.V := fun z =>
    ⟨D.bridge z.1 (C.φ (G₁ z.2)).val (C.φ (F z.2)).val,hb _ (D.bridge_mem (hd _) _)⟩
  have hA := (ContMDiff.subtypeVal_comp_iff C.V A).mp (D.bridge_smooth hsG hsF hd)
  refine ⟨Subtype.val ∘ C.φ.symm ∘ A,contMDiff_subtype_val.comp (C.φ.symm.contMDiff.comp hA),?_,?_⟩
  · intro z
    have he : A (0,z) = C.φ (G₁ z) := Subtype.ext (D.bridge_zero _ _)
    simp only [Function.comp_apply,he,C.φ.symm_apply_apply]
    rfl
  · intro z
    have he : A (1,z) = C.φ (F z) := Subtype.ext (D.bridge_one (hd z))
    simp only [Function.comp_apply,he,C.φ.symm_apply_apply]
    rfl

end Paper
end AncientKRF
end
