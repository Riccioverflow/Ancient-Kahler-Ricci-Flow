import KRFControl.Evaluate

/-! # Rank-two, rank-three and rank-four estimates for the paired tests. -/
noncomputable section
namespace AncientKRF.Harnack
variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Fintype ι]
  {e : ι → V} {w v : V} {r B : ℝ}

theorem bound_two (hw : Controlled e w 1) (A : Form V)
    (h : ∀ i j, |A (e i) (e j)| ≤ B) : |A w w| ≤ (Fintype.card ι : ℝ)^2 * B := by
  have k (i) : |A (e i) w| ≤ Fintype.card ι * (B*1) :=
    hw.bound (A (e i)) (map_add _) (fun s z => map_smul _ s z) (h i)
  exact (hw.bound (fun u => A u w) (by intros; simp) (by intros; simp) k).trans (le_of_eq (by ring))

theorem bound_three (hw : Controlled e w 1) (hv : Controlled e v r) (P : Tri V)
    (h : ∀ i j k, |P (e i) (e j) (e k)| ≤ B) :
    |P w v w| ≤ (Fintype.card ι : ℝ)^3 * B * r := by
  have k (i j) : |P (e i) (e j) w| ≤ Fintype.card ι * (B*1) :=
    hw.bound (P (e i) (e j)) (map_add _) (fun s z => map_smul _ s z) (h i j)
  have l (i) := hv.bound (fun u => P (e i) u w) (by intros; simp) (by intros; simp) (k i)
  exact (hw.bound (fun u => P u v w) (by intros; simp) (by intros; simp) l).trans (le_of_eq (by ring))

theorem bound_four (hw : Controlled e w 1) (hv : Controlled e v r) (K : Four V)
    (h : ∀ i j k l, |K (e i) (e j) (e k) (e l)| ≤ B) :
    |K w v w v| ≤ (Fintype.card ι : ℝ)^4 * B * r^2 := by
  have k (i j l) : |K (e i) (e j) (e l) v| ≤ Fintype.card ι * (B*r) :=
    hv.bound (K (e i) (e j) (e l)) (map_add _) (fun s z => map_smul _ s z) (h i j l)
  have l (i j) := hw.bound (fun u => K (e i) (e j) u v) (by intros; simp) (by intros; simp) (k i j)
  have m (i) := hv.bound (fun u => K (e i) u w v) (by intros; simp) (by intros; simp) (l i)
  exact (hw.bound (fun u => K u v w v) (by intros; simp) (by intros; simp) m).trans
    (le_of_eq (by ring))

end AncientKRF.Harnack
