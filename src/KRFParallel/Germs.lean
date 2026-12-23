import KRFExperiment.Geometry
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Transporting smooth germs of sections

The manuscript uses parallelism on a chart. Our definition tests globally
smooth sections. We use an actual bump function to pass between them.
-/
noncomputable section
open Bundle Manifold Filter Set
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
namespace AncientKRF.Parallel
set_option maxHeartbeats 1000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]

/-- A neighborhood of smoothness allows a single global test section. -/
theorem extend_field [FiniteDimensional ℝ E] [T2Space M] {x : M}
    (Y : ∀ y : M, TangentSpace I y)
    (hY : ∀ᶠ y in 𝓝 x, ContMDiffAt I I.tangent ∞ (T% Y) y) :
    ∃ Z : ∀ y : M, TangentSpace I y, ContMDiff I I.tangent ∞ (T% Z) ∧
      ∀ᶠ y in 𝓝 x, Z y = Y y := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hY
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp
    (ho.mem_nhds hx)
  refine ⟨fun y => b y • Y y, ?_, ?_⟩
  · exact ContMDiffOn.smul_section_of_tsupport (𝕜 := ℝ) (n := ∞) (V := TangentSpace I)
      b.contMDiff.contMDiffOn ho hb (fun y hy => (hU hy).contMDiffWithinAt)
  · filter_upwards [b.eventuallyEq_one] with y hy
    change b y = 1 at hy
    rw [hy, one_smul]

variable (D : PartialDiffeomorph I I M N ∞) {x : M}

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem tangent_left (hx : x ∈ D.source) (v : TangentSpace I x) :
    tangentMap I I D.symm (tangentMap I I D (⟨x,v⟩ : TangentBundle I M)) = ⟨x,v⟩ := by
  let p : TangentBundle I M := ⟨x,v⟩
  have hd : MDifferentiableAt I I D x := D.mdifferentiableAt (by simp) hx
  have hi : MDifferentiableAt I I D.symm (D x) := D.symm.mdifferentiableAt (by simp) (D.map_source hx)
  have hU : UniqueMDiffWithinAt I D.source x := D.open_source.uniqueMDiffOn x hx
  have he : ∀ y ∈ D.source, (D.symm ∘ D) y = id y := fun _ hy => D.left_inv hy
  calc
    _ = tangentMap I I (D.symm ∘ D) p := (tangentMap_comp_at p hi hd).symm
    _ = tangentMapWithin I I (D.symm ∘ D) D.source p :=
      (tangentMapWithin_eq_tangentMap (p := p) hU (hi.comp x hd)).symm
    _ = tangentMapWithin I I id D.source p := tangentMapWithin_congr (I := I) (I' := I) he p hx
    _ = tangentMap I I id p := tangentMapWithin_eq_tangentMap (p := p) hU mdifferentiableAt_id
    _ = _ := by rw [tangentMap_id]; rfl

omit [IsManifold I ∞ N] in
private theorem bundle_mk (p : TangentBundle I N) {z : N} (h : p.1 = z) :
    (⟨z,(p.2 : E)⟩ : TangentBundle I N) = p := by
  subst z
  rfl

theorem push_field [FiniteDimensional ℝ E] [T2Space N] (hx : x ∈ D.source)
    (Y : ∀ y : M, TangentSpace I y)
    (hY : ∀ᶠ y in 𝓝 x, ContMDiffAt I I.tangent ∞ (T% Y) y) :
    ∃ Z : ∀ y : N, TangentSpace I y, ContMDiff I I.tangent ∞ (T% Z) ∧
      ∀ᶠ y in 𝓝 x, mfderiv I I D y (Y y) = Z (D y) := by
  let P := tangentMap I I D ∘ (T% Y) ∘ D.symm
  let W : ∀ z : N, TangentSpace I z := fun z => (P z).2
  have hw : (T% W) =ᶠ[𝓝 (D x)] P := by
    filter_upwards [D.open_target.mem_nhds (D.map_source hx)] with z hz
    exact bundle_mk (P z) (D.right_inv hz)
  have hi : ContMDiffAt I I ∞ D.symm (D x) :=
    (D.symm.contMDiffOn (D x) (D.map_source hx)).contMDiffAt
      (D.open_target.mem_nhds (D.map_source hx))
  have ht : Tendsto D.symm (𝓝 (D x)) (𝓝 x) := by
    simpa only [show D.symm (D x) = x from D.left_inv hx] using hi.continuousAt.tendsto
  have hW : ∀ᶠ z in 𝓝 (D x), ContMDiffAt I I.tangent ∞ (T% W) z := by
    filter_upwards [D.open_target.mem_nhds (D.map_source hx), ht.eventually hY,
      eventually_eventually_nhds.mpr hw] with z hz hy he
    have hs := D.symm.map_source hz
    have hd : ContMDiffAt I I ∞ D (D.symm z) :=
      (D.contMDiffOn _ hs).contMDiffAt (D.open_source.mem_nhds hs)
    have hd' : ContMDiffAt I.tangent I.tangent ∞ (tangentMap I I D) ((T% Y) (D.symm z)) :=
      hd.contMDiffAt_tangentMap (by simp)
    exact (hd'.comp z (hy.comp z ((D.symm.contMDiffOn z hz).contMDiffAt
      (D.open_target.mem_nhds hz)))).congr_of_eventuallyEq he
  obtain ⟨Z,hZ,he⟩ := extend_field W hW
  have hd : ContMDiffAt I I ∞ D x := (D.contMDiffOn x hx).contMDiffAt (D.open_source.mem_nhds hx)
  refine ⟨Z,hZ,?_⟩
  filter_upwards [D.open_source.mem_nhds hx,hd.continuousAt.eventually he] with y hy hz
  rw [hz]
  let Q := tangentMap I I D ∘ (T% Y)
  have hq : Q (D.symm (D y)) = Q y := congrArg Q (D.left_inv hy)
  change _ = ((Q (D.symm (D y))).2 : E)
  rw [hq]
  rfl

theorem smooth_of_push (hx : x ∈ D.source)
    (Y : ∀ y : M, TangentSpace I y) (Z : ∀ z : N, TangentSpace I z)
    (hZ : ContMDiffAt I I.tangent ∞ (T% Z) (D x))
    (he : ∀ᶠ y in 𝓝 x, mfderiv I I D y (Y y) = Z (D y)) :
    ContMDiffAt I I.tangent ∞ (T% Y) x := by
  have hd : ContMDiffAt I I ∞ D x := (D.contMDiffOn x hx).contMDiffAt (D.open_source.mem_nhds hx)
  have hi : ContMDiffAt I I ∞ D.symm (D x) :=
    (D.symm.contMDiffOn (D x) (D.map_source hx)).contMDiffAt
      (D.open_target.mem_nhds (D.map_source hx))
  have hi' : ContMDiffAt I.tangent I.tangent ∞ (tangentMap I I D.symm) ((T% Z) (D x)) :=
    hi.contMDiffAt_tangentMap (by simp)
  apply (hi'.comp x (hZ.comp x hd)).congr_of_eventuallyEq
  filter_upwards [he,D.open_source.mem_nhds hx] with y hy hs
  change (⟨y,Y y⟩ : TangentBundle I M) = tangentMap I I D.symm ⟨D y,Z (D y)⟩
  rw [← hy]
  exact (tangent_left D hs (Y y)).symm

end AncientKRF.Parallel
