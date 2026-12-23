import KRFAdvanced.Hamilton

/-!
# Compactness for orthogonal endomorphisms of varying inner products

One free ultrafilter works for all fibers. Convergence in this file makes
no assertion of differentiability in the base variable.
-/
noncomputable section
open Filter Set
open scoped Topology

namespace AncientKRF.LinearLimit

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {l : Filter ℕ}

/-- In finite dimension pointwise convergence of linear maps allows the
argument to vary. -/
theorem moving {A : ℕ → V →ₗ[ℝ] W} {B : V →ₗ[ℝ] W}
    (h : ∀ v, Tendsto (fun i => A i v) l (𝓝 (B v)))
    {x : ℕ → V} {y : V} (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => A i (x i)) l (𝓝 (B y)) := by
  let b := Module.finBasis ℝ V
  have expansion (T : V →ₗ[ℝ] W) (u : V) :
      ∑ j, b.coord j u • T (b j) = T u := by
    simp only [Module.Basis.coord_apply, ← map_smul, ← map_sum, b.sum_repr]
  have hsum := tendsto_finsetSum Finset.univ (fun j _ =>
    (((b.coord j).continuous_of_finiteDimensional.tendsto y).comp hx).smul (h (b j)))
  simpa only [Function.comp_apply, expansion] using hsum

abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :=
  V →ₗ[ℝ] V →ₗ[ℝ] ℝ

theorem moving_form {g : ℕ → Form V} {G : Form V}
    (h : ∀ u v, Tendsto (fun i => g i u v) l (𝓝 (G u v)))
    {x y : ℕ → V} {u v : V} (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) :
    Tendsto (fun i => g i (x i) (y i)) l (𝓝 (G u v)) := by
  apply moving (A := fun i => g i (x i)) (B := G u) _ hy
  intro z
  exact moving (A := fun i => (g i).flip z) (B := G.flip z) (fun w => h w z) hx

def U := Ultrafilter.of (atTop : Filter ℕ)
abbrev L : Filter ℕ := ↑U
theorem cofinal : L ≤ atTop := Ultrafilter.of_le _

theorem compact_limit {a : ℕ → V} (h : ∀ i, ‖a i‖ ≤ 1) :
    ∃ b, Tendsto a L (𝓝 b) := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  have ha : Metric.closedBall (0 : V) 1 ∈ Ultrafilter.map a U := by
    change ∀ᶠ i in L, a i ∈ Metric.closedBall (0 : V) 1
    exact Eventually.of_forall (fun i => by simpa using h i)
  obtain ⟨b,_,hb⟩ := (isCompact_closedBall (0 : V) 1).ultrafilter_le_nhds' _ ha
  exact ⟨b, hb⟩

/-- Compactify z by recording the pair (r, r z) with r = 1 / (1 + ‖z‖).
The limit metric is positive definite, so no limit can have r = 0. -/
theorem vector_limit {g : ℕ → Form V} {G : Form V}
    (hg : ∀ u v, Tendsto (fun i => g i u v) L (𝓝 (G u v)))
    (pos : ∀ u, u ≠ 0 → 0 < G u u)
    {z : ℕ → V} {q : ℝ} (hz : Tendsto (fun i => g i (z i) (z i)) L (𝓝 q)) :
    ∃ b, Tendsto z L (𝓝 b) := by
  let r := fun i => (1 + ‖z i‖)⁻¹
  let w := fun i => r i • z i
  have hp (i) : 0 < r i := by unfold r; positivity
  have unit (i) : r i + ‖w i‖ = 1 := by
    rw [show w i = r i • z i from rfl, norm_smul, Real.norm_of_nonneg (hp i).le]
    unfold r
    field_simp
  obtain ⟨s,hs⟩ := compact_limit (a := r) (fun i => by
    rw [Real.norm_of_nonneg (hp i).le]
    linarith [unit i, norm_nonneg (w i)])
  obtain ⟨b,hb⟩ := compact_limit (a := w) (fun i => by linarith [unit i, hp i])
  have normeq : s + ‖b‖ = 1 := tendsto_nhds_unique (hs.add hb.norm)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (unit i).symm))
  have len : G b b = s * (s * q) := by
    apply tendsto_nhds_unique (moving_form hg hb hb)
    refine (hs.mul (hs.mul hz)).congr' (Eventually.of_forall fun i => ?_)
    simp [w]
  have hne : s ≠ 0 := by
    intro hs0
    have hbn : b ≠ 0 := by intro h; simp [hs0,h] at normeq
    have := pos b hbn
    simp [hs0] at len
    exact this.ne' len
  refine ⟨s⁻¹ • b, ((hs.inv₀ hne).smul hb).congr' (Eventually.of_forall fun i => ?_)⟩
  exact inv_smul_smul₀ (hp i).ne' _

theorem endomorphism_limit {g : ℕ → Form V} {G : Form V}
    (hg : ∀ u v, Tendsto (fun i => g i u v) L (𝓝 (G u v)))
    (pos : ∀ u, u ≠ 0 → 0 < G u u)
    (A : ℕ → V →ₗ[ℝ] V)
    (ho : ∀ᶠ i in L, ∀ v, g i (A i v) (A i v) = g i v v) :
    ∃ J : V →ₗ[ℝ] V, ∀ v, Tendsto (fun i => A i v) L (𝓝 (J v)) := by
  have lim (v : V) : ∃ b, Tendsto (fun i => A i v) L (𝓝 b) :=
    vector_limit hg pos ((hg v v).congr' (ho.mono (fun _ h => (h v).symm)))
  choose f hf using lim
  refine ⟨⟨⟨f, ?_⟩, ?_⟩,hf⟩
  · intro v w
    exact tendsto_nhds_unique (hf (v+w)) (((hf v).add (hf w)).congr'
      (Eventually.of_forall fun i => (map_add (A i) v w).symm))
  · intro a v
    exact tendsto_nhds_unique (hf (a • v)) (((hf v).const_smul a).congr'
      (Eventually.of_forall fun i => (map_smul (A i) a v).symm))

end AncientKRF.LinearLimit
