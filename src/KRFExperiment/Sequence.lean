import KRFExperiment.Volume

/-! # A sequence of parabolic rescalings for Lemma 3.2 -/
noncomputable section
open Bundle Manifold Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric.SolutionBasic

namespace AncientKRF
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

def tolerance (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

theorem tolerance_pos (i : ℕ) : 0 < tolerance i := by unfold tolerance; positivity

theorem tolerance_le_one (i : ℕ) : tolerance i ≤ 1 := by
  unfold tolerance
  rw [div_le_iff₀ (by positivity), one_mul]
  exact le_add_of_nonneg_left (by positivity)

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- The offset A allows all terms to be restricted to the same open interval. -/
structure Blowups (F : AncientFlow I M) (J : TangentJ I M) (κ A : ℝ) where
  time : ℕ → ℝ
  center : ℕ → M
  neg : ∀ i, time i < 0
  pos : ∀ i, 0 < F.S.scalar (time i) (center i)
  depth : ∀ i : ℕ, A + (i : ℝ) < -time i * F.S.scalar (time i) (center i)
  window : ∀ i, NormalizedWindow (F.zoom (time i) (pos i)) J (center i) κ
    (A + (i : ℝ)) (tolerance i)

variable {F : AncientFlow I M} {J : TangentJ I M} {κ A : ℝ}

def Blowups.term (B : Blowups F J κ A) (i : ℕ) : SolutionFamily (I := I) (M := M) :=
  F.zoom (B.time i) (B.pos i)

theorem Blowups.curvature (B : Blowups F J κ A) (i : ℕ) (s : ℝ) (hs : |s| ≤ A) (x : M) :
    rmNorm ((B.term i).metric s) x ≤ 4 * (Module.finrank ℝ E : ℝ)^2 := by
  have hu := (B.window i).curvature s (hs.trans (le_add_of_nonneg_right (by positivity))) x
  refine hu.trans ?_
  have hi := tolerance_le_one i
  nlinarith [mul_nonneg (sq_nonneg (Module.finrank ℝ E : ℝ)) (sub_nonneg.mpr hi)]

variable [I.Boundaryless] [BoundarylessManifold I M]

theorem AncientFlow.KappaSolution.blowups (h : F.KappaSolution J κ)
    (fail : ¬ F.IsTypeI) (ha : 0 < A) : Nonempty (Blowups F J κ A) := by
  have sel (i : ℕ) := h.window fail (show 0 < A + (i : ℝ) by positivity) (tolerance_pos i)
  choose t ht p hq hw using sel
  exact ⟨⟨t,p,ht,hq,fun i => (hw i).1,fun i => (hw i).2⟩⟩

theorem Blowups.escape (B : Blowups F J κ A) (hu : F.UniformCurvature) :
    Tendsto B.time atTop atBot := by
  obtain ⟨C,_,hC⟩ := hu
  let D := (Module.finrank ℝ E : ℝ)^2 * C
  apply tendsto_atBot.mpr
  intro b
  obtain ⟨j,hj⟩ := exists_nat_gt (-b * D - A)
  filter_upwards [eventually_ge_atTop j] with i hij
  have hi : (j : ℝ) ≤ i := by exact_mod_cast hij
  have hQ : F.S.scalar (B.time i) (B.center i) ≤ D :=
    (scalar_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hC _ (B.neg i).le _) (sq_nonneg _))
  by_contra! bad
  have hb := mul_le_mul (neg_le_neg bad.le) hQ (B.pos i).le
    (neg_nonneg.mpr (bad.le.trans (B.neg i).le))
  linarith [B.depth i]

end AncientKRF
end
