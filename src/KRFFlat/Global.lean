import KRFFlat.Frame
import KRFFlat.Glue

/-! # Global parallel extension through any vector of a flat parallel subbundle. -/
noncomputable section
open Bundle Manifold Set Function Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Comparison.NormalCoordinates
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Radial
namespace AncientKRF.Flat
set_option maxHeartbeats 800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
open DifferentialGeometry.Geometry.Connection
variable {g : SmoothRiemannianMetric I M} {K : Subspaces I M}
variable [FiniteDimensional ℝ E]

omit [CompleteSpace E] in
theorem evaluation_bijective (rk : ∀ p q, Module.finrank ℝ (K p) = Module.finrank ℝ (K q))
    {p : M} {U : Set M} {L : K p →ₗ[ℝ] SmoothField I M} (reg : RegularFrame g K p U L)
    (hp : p ∈ U) (o : IsOpen U) (c : IsConnected U) (x : M) (hx : x ∈ U) :
    Bijective (fun v => (⟨L v x, (reg v).2.2 x hx⟩ : K x)) := by
  let T : K p →ₗ[ℝ] K x :=
    { toFun := fun v => ⟨L v x,(reg v).2.2 x hx⟩
      map_add' := by intro a b; apply Subtype.ext; simp only [map_add]; rfl
      map_smul' := by intro r a; apply Subtype.ext; simp only [map_smul]; rfl }
  have inj : Injective T := by
    intro a b h
    have d : L a x = L b x := congrArg Subtype.val h
    have e := (reg a).2.1.unique (reg b).2.1 o c.isPreconnected hx d p hp
    rw [(reg a).1,(reg b).1] at e
    exact Subtype.ext e
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rk p x)).mp inj⟩

omit [CompleteSpace E] in
theorem agree {U V : Set M} (o : IsOpen U) (r : IsOpen V)
    {X Y : SmoothField I M} (a : ParallelOn g U X) (b : ParallelOn g V Y)
    {x : M} (hx : x ∈ U) (kx : x ∈ V) (e : X x = Y x) :
    ∀ᶠ y in 𝓝 x, X y = Y y := by
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  obtain ⟨W,sub,ow,hw,c⟩ := (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance)
    x _ ((o.inter r).mem_nhds ⟨hx,kx⟩)
  have s : ParallelOn g W X := ⟨fun y _ => X.contMDiff y, fun y h => a.zero y (sub h).1⟩
  have t : ParallelOn g W Y := ⟨fun y _ => Y.contMDiff y, fun y h => b.zero y (sub h).2⟩
  exact (ow.eventually_mem hw).mono fun y h => s.unique t ow c.isPreconnected hw e y h

variable [T2Space M] [BoundarylessManifold I M] [T2Space (TangentBundle I M)]
  [SimplyConnectedSpace M]

theorem global_parallel (inv : Invariant g K) (curv : Nullity g K)
    (rk : ∀ p q, Module.finrank ℝ (K p) = Module.finrank ℝ (K q))
    (p : M) (v : TangentSpace I p) (hv : v ∈ K p) :
    ∃ X : SmoothField I M, X p = v ∧ ParallelField g X ∧ ∀ x, X x ∈ K x := by
  classical
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  choose U self op con L reg using local_frame inv curv
  let f : ∀ q, K q → ∀ y, K y := fun q w y =>
    if a : y ∈ U q then ⟨L q w y,(reg q w).2.2 y a⟩ else 0
  have bij (q x : M) (hx : x ∈ U q) : Bijective (fun w => f q w x) := by
    simp only [f, dite_eq_left hx]
    exact evaluation_bijective rk (reg q) (self q) (op q) (con q) x hx
  have overlap (a : M) (w : K a) (b : M) (z : K b) (x : M) (ha : x ∈ U a) (hb : x ∈ U b)
      (e : f a w x = f b z x) : ∀ᶠ y in 𝓝 x, f a w y = f b z y := by
    have m : L a w x = L b z x := by
      simpa only [f, dite_eq_left ha, dite_eq_left hb] using congrArg Subtype.val e
    have d := agree (op a) (op b) (reg a w).2.1 (reg b z).2.1 ha hb m
    filter_upwards [d,(op a).mem_nhds ha,(op b).mem_nhds hb] with y ey ay by'
    apply Subtype.ext
    simp only [f, dite_eq_left ay, dite_eq_left by', ey]
  obtain ⟨S,sp,si⟩ := glue U op self f bij overlap p ⟨v,hv⟩
  let X : ∀ x : M, TangentSpace I x := fun x => (S x).val
  have rep (x : M) : ∃ w : K x, ∀ᶠ y in 𝓝 x, X y = L x w y := by
    obtain ⟨w,e⟩ := si x
    refine ⟨w,?_⟩
    filter_upwards [e,(op x).mem_nhds (self x)] with y ey hy
    simpa only [X, f, dite_eq_left hy] using congrArg Subtype.val ey
  have sm : ContMDiff I I.tangent ∞ (T% X) := by
    intro x
    obtain ⟨w,hw⟩ := rep x
    exact ((L x w).contMDiff x).congr_of_eventuallyEq
      (hw.mono fun y e => congrArg (fun t => (⟨y,t⟩ : TangentBundle I M)) e)
  refine ⟨⟨X,sm⟩,congrArg Subtype.val sp,?_,fun x => (S x).property⟩
  intro x u
  obtain ⟨w,hw⟩ := rep x
  have m := (leviCivitaConnection g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    (x := x) (σ := X) (σ' := L x w) (sm.mdifferentiableAt (by simp))
    ((L x w).contMDiff.mdifferentiableAt (by simp)) univ_mem hw
  exact (DFunLike.congr_fun m u).trans ((reg x w).2.1.zero x (self x) u)

end AncientKRF.Flat
