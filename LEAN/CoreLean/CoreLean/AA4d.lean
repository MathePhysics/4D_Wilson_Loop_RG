module

public import CoreLean.AA4b
public import CoreLean.AA4c
public import CoreLean.SA2j

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA4d: the bounds of `K`, `ψ`, `p` in the unit `a_j`

From the five numbers `eq:local-divergence-size` on `Y^♯` (`LocalSizeAt`), at the sites of a set `Q` (in the
application `□̃⁹`) which lie in `Y^♯` with `j ≤ sc + 1` and `a_j ≤ La(x)`, and whose pairs of cells have their boxes in
`Y^♯`: `a_j²‖K‖, a_j²‖ψ‖ ≤ L²γ₀`, `a_j³‖p‖ ≤ L³γ₀`, and every Hölder quotient of `K` and `ψ` in the unit `a_j` is at
most `2L³γ₀` (`family_holder_aj`).
* `LocalSizeAt.mono`, `localSize_K_sup`, `localSize_ψ_sup`, `localSize_p_sup`, `localSize_K_hol`, `localSize_ψ_hol`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {βd γ₀ : ℝ}
  {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
  {Q : Set (Site (SequenceAverages.N0 S))} {j : ℕ}

/-- The bounds of the second entry on a set hold on every subset. -/
theorem LocalSizeAt.mono {S : SeqDom} {X X' : Set (Tor (ellT S.L S.mT))} (hX : X ⊆ X') {U : Config N (SequenceAverages.N0 S)} {βd γ₀ : ℝ}
    (hβ : 0 ≤ βd) {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (h : LocalSizeAt X' U βd γ₀ K ψ p) : LocalSizeAt X U βd γ₀ K ψ p := by
  intro x hx
  obtain ⟨h1, h2, h3, h4, h5⟩ := h x (hX hx)
  have hP : ∀ {μ ν y}, PlaqIn (RetainedSmallField.fineSet S X) μ ν y → PlaqIn (RetainedSmallField.fineSet S X') μ ν y := fun h => ⟨hX h.1, hX h.2.1, hX h.2.2.1, hX h.2.2.2⟩
  refine ⟨fun μ ν hμν hp => h1 μ ν hμν (hP hp), (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans h2, h3, (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans h4,
    fun μ hμ => h5 μ ⟨⟨hX hμ.1.1, hX hμ.1.2⟩, fun ν hν => ⟨hP (hμ.2 ν hν).1, hP (hμ.2 ν hν).2⟩⟩⟩
  · exact holderNormOn_mono S.Lpos le_rfl hβ fun i y y' γ h _ _ _ => ⟨⟨h.1, h.2.1, h.2.2.trans hX⟩, rfl⟩
  · exact holderNormOn_mono S.Lpos le_rfl hβ fun i y y' γ h _ _ _ => ⟨⟨h.1, h.2.trans hX⟩, rfl⟩

theorem unit_sq_le {x : Site (SequenceAverages.N0 S)} (hu : sp S.L S.k j ≤ (S.L : ℝ) * vectorBlockSpacing S x)
    (m : ℕ) : sp S.L S.k j ^ m ≤ (S.L : ℝ) ^ m * vectorBlockSpacing S x ^ m := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Lattices.sp_pos S.Lpos _).le hu m

theorem localSize_K_sup (h : LocalSizeAt X U βd γ₀ K ψ p) (hKa : ∀ μ ν x, K ν μ x = -K μ ν x) (hγ₀ : 0 ≤ γ₀)
    (hQ : ∀ x ∈ Q, x ∈ fineSet S X ∧ sp S.L S.k j ≤ (S.L : ℝ) * vectorBlockSpacing S x)
    (i : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : plaqIn Q i x) :
    sp S.L S.k j ^ 2 * ‖K i.1 i.2 x‖ ≤ (S.L : ℝ) ^ 2 * γ₀ := by
  obtain ⟨μ, ν⟩ := i
  by_cases hμν : μ = ν
  · subst hμν
    rw [K_diag hKa, norm_zero, mul_zero]; positivity
  have hP : PlaqIn (fineSet S X) μ ν x :=
    ⟨(hQ _ hx.1).1, (hQ _ hx.2.1).1, (hQ _ hx.2.2.1).1, (hQ _ hx.2.2.2).1⟩
  have h1 := (h x (hQ x hx.1).1).1 μ ν hμν hP
  calc sp S.L S.k j ^ 2 * ‖K μ ν x‖ ≤ ((S.L : ℝ) ^ 2 * vectorBlockSpacing S x ^ 2) * ‖K μ ν x‖ :=
        mul_le_mul_of_nonneg_right (unit_sq_le (hQ x hx.1).2 2) (norm_nonneg _)
    _ = (S.L : ℝ) ^ 2 * (vectorBlockSpacing S x ^ 2 * ‖K μ ν x‖) := by ring
    _ ≤ (S.L : ℝ) ^ 2 * γ₀ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem localSize_ψ_sup (h : LocalSizeAt X U βd γ₀ K ψ p)
    (hQ : ∀ x ∈ Q, x ∈ fineSet S X ∧ sp S.L S.k j ≤ (S.L : ℝ) * vectorBlockSpacing S x)
    (x : Site (SequenceAverages.N0 S)) (hx : x ∈ Q) :
    sp S.L S.k j ^ 2 * ‖ψ x‖ ≤ (S.L : ℝ) ^ 2 * γ₀ := by
  have h1 := (h x (hQ x hx).1).2.2.1
  calc sp S.L S.k j ^ 2 * ‖ψ x‖ ≤ ((S.L : ℝ) ^ 2 * vectorBlockSpacing S x ^ 2) * ‖ψ x‖ :=
        mul_le_mul_of_nonneg_right (unit_sq_le (hQ x hx).2 2) (norm_nonneg _)
    _ = (S.L : ℝ) ^ 2 * (vectorBlockSpacing S x ^ 2 * ‖ψ x‖) := by ring
    _ ≤ (S.L : ℝ) ^ 2 * γ₀ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem localSize_p_sup (h : LocalSizeAt X U βd γ₀ K ψ p)
    (hQ : ∀ x ∈ Q, x ∈ fineSet S X ∧ sp S.L S.k j ≤ (S.L : ℝ) * vectorBlockSpacing S x)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ Q) (hI : IsInteriorBond S (fineSet S X) μ x) :
    sp S.L S.k j ^ 3 * ‖p μ x‖ ≤ (S.L : ℝ) ^ 3 * γ₀ := by
  have h1 := (h x (hQ x hx).1).2.2.2.2 μ hI
  calc sp S.L S.k j ^ 3 * ‖p μ x‖ ≤ ((S.L : ℝ) ^ 3 * vectorBlockSpacing S x ^ 3) * ‖p μ x‖ :=
        mul_le_mul_of_nonneg_right (unit_sq_le (hQ x hx).2 3) (norm_nonneg _)
    _ = (S.L : ℝ) ^ 3 * (vectorBlockSpacing S x ^ 3 * ‖p μ x‖) := by ring
    _ ≤ (S.L : ℝ) ^ 3 * γ₀ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The corners of the plaquettes of `Q` lie in `Q`. -/
theorem offSite_squareOffsets {i : Fin 4 × Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : plaqIn Q i x) :
    ∀ o ∈ squareOffsets i.1 i.2, offSite S x o ∈ Q := by
  intro o ho
  simp only [squareOffsets, Finset.mem_insert, Finset.mem_singleton] at ho
  rcases ho with rfl | rfl | rfl | rfl
  · exact (offSite_zero S x).symm ▸ hx.1
  · exact (offSite_single S x i.1).symm ▸ hx.2.1
  · exact (offSite_single S x i.2).symm ▸ hx.2.2.1
  · exact (offSite_single_add S x i.1 i.2).symm ▸ hx.2.2.2

theorem localSize_K_hol (G : GaugeGroup N) (hU : ∀ μ x, U μ x ∈ G.carrier) (h : LocalSizeAt X U βd γ₀ K ψ p)
    (hKa : ∀ μ ν x, K ν μ x = -K μ ν x) (hγ₀ : 0 ≤ γ₀) {β : ℝ} (hβ0 : 0 ≤ β) (hββ : β ≤ βd) (hβd1 : βd ≤ 1)
    (hQ : ∀ x ∈ Q, x ∈ fineSet S X ∧ j ≤ S.toDomSeq.sc x + 1 ∧
      sp S.L S.k j ≤ (S.L : ℝ) * vectorBlockSpacing S x)
    (hbox : ∀ x ∈ Q, ∀ x' ∈ Q, ∀ (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty), (∀ o ∈ O, ∀ ν, 0 ≤ o ν) →
      (∀ o ∈ O, ∀ ν, o ν ≤ 1) → (∀ o ∈ O, offSite S x o ∈ Q) → (∀ o ∈ O, offSite S x' o ∈ Q) → pairBox S O hO x x' ⊆ X)
    (i : Fin 4 × Fin 4) (x x' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S)))
    (hx : plaqIn Q i x) (hx' : plaqIn Q i x') (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L ^ j)
    (hγ : Transports.IsShortest x x' γ) :
    sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
      ‖Ad (U.hol γ) (K i.1 i.2 x') - K i.1 i.2 x‖) ≤ 2 * (S.L : ℝ) ^ 3 * γ₀ := by
  obtain ⟨μ, ν⟩ := i
  have hQ' : ∀ x ∈ Q, x ∈ fineSet S X ∧ sp S.L S.k j ≤ (S.L : ℝ) * vectorBlockSpacing S x :=
    fun x hx => ⟨(hQ x hx).1, (hQ x hx).2.2⟩
  by_cases hμν : μ = ν
  · subst hμν
    simp only [K_diag hKa, sub_zero]
    rw [show Ad (U.hol γ) (0 : Mat) = 0 by simp [Ad], norm_zero, mul_zero, mul_zero]; positivity
  refine family_holder_aj G U hU (fun i : Fin 4 × Fin 4 => K i.1 i.2) hβ0 hββ hβd1 hγ₀ (μ, ν) hne hd
    (hQ x hx.1).2.1 (localSize_K_sup h hKa hγ₀ hQ' (μ, ν) x hx) (localSize_K_sup h hKa hγ₀ hQ' (μ, ν) x' hx')
    fun hdL => ?_
  have hH := (h x (hQ x hx.1).1).2.1
  have hv := vectorBlockSpacing_pos S x
  have hle : holderNormOn S.L (S.toDomSeq.sc x) U βd (fun q : Fin 4 × Fin 4 => K q.1 q.2)
      (fun q y y' => y = x ∧ q.1 ≠ q.2 ∧
        pairBox S (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) y y' ⊆ X) ≤
      γ₀ / vectorBlockSpacing S x ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hH
  have hterm := (holderNormOn_le_iff (by positivity)).1 hle (μ, ν) x x' γ
    ⟨rfl, hμν, hbox x hx.1 x' hx'.1 _ _ (squareOffsets_nonneg _ _) (squareOffsets_le_one hμν)
      (offSite_squareOffsets hx) (offSite_squareOffsets hx')⟩ hne hdL hγ
  rw [le_div_iff₀ (by positivity)] at hterm
  rw [mul_comm]; exact hterm

theorem localSize_ψ_hol (G : GaugeGroup N) (hU : ∀ μ x, U μ x ∈ G.carrier) (h : LocalSizeAt X U βd γ₀ K ψ p)
    (hγ₀ : 0 ≤ γ₀) {β : ℝ} (hβ0 : 0 ≤ β) (hββ : β ≤ βd) (hβd1 : βd ≤ 1)
    (hQ : ∀ x ∈ Q, x ∈ fineSet S X ∧ j ≤ S.toDomSeq.sc x + 1 ∧
      sp S.L S.k j ≤ (S.L : ℝ) * vectorBlockSpacing S x)
    (hbox : ∀ x ∈ Q, ∀ x' ∈ Q, ∀ (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty), (∀ o ∈ O, ∀ ν, 0 ≤ o ν) →
      (∀ o ∈ O, ∀ ν, o ν ≤ 1) → (∀ o ∈ O, offSite S x o ∈ Q) → (∀ o ∈ O, offSite S x' o ∈ Q) → pairBox S O hO x x' ⊆ X)
    (x x' : Site (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S)))
    (hx : x ∈ Q) (hx' : x' ∈ Q) (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L ^ j)
    (hγ : Transports.IsShortest x x' γ) :
    sp S.L S.k j ^ 2 * (((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) *
      ‖Ad (U.hol γ) (ψ x') - ψ x‖) ≤ 2 * (S.L : ℝ) ^ 3 * γ₀ := by
  have hQ' : ∀ x ∈ Q, x ∈ fineSet S X ∧ sp S.L S.k j ≤ (S.L : ℝ) * vectorBlockSpacing S x :=
    fun x hx => ⟨(hQ x hx).1, (hQ x hx).2.2⟩
  refine family_holder_aj G U hU (fun _ : Unit => ψ) hβ0 hββ hβd1 hγ₀ () hne hd
    (hQ x hx).2.1 (localSize_ψ_sup h hQ' x hx) (localSize_ψ_sup h hQ' x' hx') fun hdL => ?_
  have hH := (h x (hQ x hx).1).2.2.2.1
  have hv := vectorBlockSpacing_pos S x
  have hle : holderNormOn S.L (S.toDomSeq.sc x) U βd (fun _ : Unit => ψ)
      (fun _ y y' => y = x ∧ pairBox S siteOffsets siteOffsets_nonempty y y' ⊆ X) ≤
      γ₀ / vectorBlockSpacing S x ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]; exact hH
  have hterm := (holderNormOn_le_iff (by positivity)).1 hle () x x' γ
    ⟨rfl, hbox x hx x' hx' _ _
      (by intro o ho ν; simp only [siteOffsets, Finset.mem_singleton] at ho; subst ho; simp)
      (by intro o ho ν; simp only [siteOffsets, Finset.mem_singleton] at ho; subst ho; simp)
      (fun o ho => by obtain rfl := Finset.mem_singleton.1 ho; exact (offSite_zero S x).symm ▸ hx)
      (fun o ho => by obtain rfl := Finset.mem_singleton.1 ho; exact (offSite_zero S x').symm ▸ hx')⟩ hne hdL hγ
  rw [le_div_iff₀ (by positivity)] at hterm
  rw [mul_comm]; exact hterm

end WalkFamilies
end CoreLean

end
