import KRFFlat.Local

/-! # Extending a basis of the null space and evaluating on nearby fibers. -/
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
variable [FiniteDimensional ℝ E] [T2Space M] [BoundarylessManifold I M]
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
variable {g : SmoothRiemannianMetric I M} {K : Subspaces I M}
variable [T2Space (TangentBundle I M)]
open DifferentialGeometry.Geometry.Exponential

def RegularFrame (g : SmoothRiemannianMetric I M) (K : Subspaces I M)
    (p : M) (U : Set M) (L : K p →ₗ[ℝ] SmoothField I M) : Prop :=
  ∀ v : K p, L v p = v.val ∧ ParallelOn g U (L v) ∧ ∀ x ∈ U, L v x ∈ K x

omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [T2Space (TangentBundle I M)]
  [CompleteSpace E] in
theorem frame_of_basis {ι : Type*} {p : M} (b : Module.Basis ι ℝ (K p))
    {U : Set M} (W : ι → SmoothField I M)
    (hW : ∀ i, W i p = (b i).val ∧ ∀ y ∈ U, W i y ∈ K y ∧
      ∀ q, leviCivitaConnection g (W i) y q = 0) :
    RegularFrame g K p U (b.constr ℝ W) := by
  let L := b.constr ℝ W
  let D := leviCivitaConnection g
  let P := fun v : K p => L v p = v.val ∧
    ∀ y ∈ U, L v y ∈ K y ∧ ∀ q, D (L v) y q = 0
  intro v
  have s : v ∈ Submodule.span ℝ (range b) := b.span_eq ▸ Submodule.mem_top
  have h : P v := by
    refine Submodule.span_induction (p := fun x _ => P x) ?_ ?_ ?_ ?_ s
    · rintro _ ⟨i,rfl⟩
      unfold P L
      rw [b.constr_basis]
      exact hW i
    · unfold P
      rw [map_zero]
      refine ⟨rfl, fun y _ => ⟨(K y).zero_mem,fun q => ?_⟩⟩
      change D 0 y q = 0
      rw [D.zero]
      rfl
    · intro a b _ _ ha hb
      unfold P
      rw [map_add]
      refine ⟨?_,fun y hy => ⟨(K y).add_mem (ha.2 y hy).1 (hb.2 y hy).1,fun q => ?_⟩⟩
      · exact congrArg₂ (· + ·) ha.1 hb.1
      · change D ((L a : ∀ y : M, TangentSpace I y) + L b) y q = _
        rw [D.isCovariantDerivativeOnUniv.add
          ((L a).contMDiff.mdifferentiableAt (by simp))
          ((L b).contMDiff.mdifferentiableAt (by simp)), add_apply, (ha.2 y hy).2, (hb.2 y hy).2,
          zero_add]
    · intro r a _ ha
      unfold P
      rw [map_smul]
      refine ⟨?_,fun y hy => ⟨(K y).smul_mem r (ha.2 y hy).1,fun q => ?_⟩⟩
      · exact congrArg (r • ·) ha.1
      · change D (r • (L a : ∀ y : M, TangentSpace I y)) y q = _
        rw [D.isCovariantDerivativeOnUniv.smul_const r
          ((L a).contMDiff.mdifferentiableAt (by simp)), smul_apply, (ha.2 y hy).2, smul_zero]
  exact ⟨h.1, ⟨fun y _ => (L v).contMDiff y, fun y hy => (h.2 y hy).2⟩,
    fun y hy => (h.2 y hy).1⟩

theorem local_frame (inv : Invariant g K) (curv : Nullity g K)
    (p : M) : ∃ U : Set M, p ∈ U ∧ IsOpen U ∧ IsConnected U ∧
      ∃ L : K p →ₗ[ℝ] SmoothField I M, RegularFrame g K p U L := by
  let b := Module.finBasis ℝ (K p)
  choose W eq h using fun i => local_parallel inv curv p (b i).val (b i).property
  have all := Filter.eventually_all.mpr h
  let _ : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  obtain ⟨U,sub,o,hp,c⟩ := (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance)
    p _ all
  exact ⟨U,hp,o,c,b.constr ℝ W,frame_of_basis b W (fun i => ⟨eq i,fun _ hy => sub hy i⟩)⟩

end AncientKRF.Flat
