import KRFRank.Dimension
import DifferentialGeometry.Topology.LocalHomeomorph.Global
import DifferentialGeometry.Topology.Manifold.InverseFunctionTheorem.Injective

/-! # A compact immersion of full Ricci rank forces the positive factor to be compact -/
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph
open DifferentialGeometry.Geometry.Metric.SolutionBasic
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Topology.Covering.UniversalCover

namespace AncientKRF
open Product Whole
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {F : AncientFlow (𝓡 n) M} {J : TangentJ (𝓡 n) M} {κ : ℝ}

attribute [local instance] RicciFactor.topology RicciFactor.charted RicciFactor.smooth
  RicciFactor.t2 RicciFactor.sigma RicciFactor.simply

open DifferentialGeometry.Geometry.Metric.Convergence.Naturality
variable {d k : ℕ} {c : ℝ} {C : RicciFactor.{u} d c}
  {E H Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

omit [ConnectedSpace M] [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ Y] in
theorem Product.Models.project_positive (hm : Product.Models C k F J)
    {t : ℝ} (ht : t ≤ 0) {f : Y → M} (hf : ContMDiff I (𝓡 n) ∞ f)
    (hp : ∀ x, ∀ v : TangentSpace I x, v ≠ 0 →
      0 < ricciTensor (F.S.metric t) (f x)
        (mfderiv I (𝓡 n) f x v) (mfderiv I (𝓡 n) f x v)) :
    ∃ r : Y → C.N, ContMDiff I (𝓡 d) ∞ r ∧
      ∀ x, Function.Injective (mfderiv I (𝓡 d) r x) := by
  obtain ⟨e,_,hg⟩ := hm
  let R := (𝓡 d).prod 𝓘(ℝ,CSpace k)
  let l := e.symm ∘ f
  have hl : ContMDiff I R ∞ l := e.symm.contMDiff.comp hf
  have he : e ∘ l = f := by funext x; exact e.apply_symm_apply _
  rw [← he] at hp
  refine ⟨Prod.fst ∘ l,contMDiff_fst.comp hl,?_⟩
  intro x
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  by_contra hn
  have h := hp x v hn
  have hl' := hl.mdifferentiableAt (x := x) (by decide)
  rw [mfderiv_comp_apply x mdifferentiableAt_fst hl',mfderiv_fst] at hv
  let w := mfderiv I R l x v
  change w.1 = 0 at hv
  have hr := ricciTensor_cross (F.S.metric t) e (l x) w w
  rw [hg t ht,ricciTensor_productMetric,euclideanMetric_ricciTensor,add_zero,hv,map_zero] at hr
  rw [mfderiv_comp_apply x (e.contMDiff.mdifferentiableAt (by decide)) hl'] at h
  exact h.ne hr

omit [ConnectedSpace M] in
theorem Product.Models.compact_of_full [CompactSpace Y] [Nonempty Y]
    (hm : Product.Models C k F J) (he : Module.finrank ℝ E = d)
    {t : ℝ} (ht : t ≤ 0) {f : Y → M} (hf : ContMDiff I (𝓡 n) ∞ f)
    (hp : ∀ x, ∀ v : TangentSpace I x, v ≠ 0 →
      0 < ricciTensor (F.S.metric t) (f x)
        (mfderiv I (𝓡 n) f x v) (mfderiv I (𝓡 n) f x v)) :
    CompactSpace C.N := by
  obtain ⟨r,hr,hi⟩ := hm.project_positive ht hf hp
  have hd : IsLocalDiffeomorph I (𝓡 d) ∞ r := fun x =>
    DifferentialGeometry.Topology.Manifold.isLocalDiffeomorphAt_of_injective_mfderiv
      hr.contMDiffOn isOpen_univ (mem_univ x)
      (by rw [finrank_euclideanSpace_fin,he]) (hi x)
  exact (surjective_of_isOpenMap_of_compact_of_preconnected hd.isOpenMap hr.continuous
    (range_nonempty r)).compactSpace hr.continuous

end AncientKRF
end
