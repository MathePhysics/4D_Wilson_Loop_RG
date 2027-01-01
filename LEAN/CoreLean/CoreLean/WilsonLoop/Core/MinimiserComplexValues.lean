module

public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages
public import CoreLean.WilsonLoop.Core.ComplexMinimiserNear
public import CoreLean.WilsonLoop.GaugeGroup.ExpAnalytic

/-!
# The minimiser at complex data has values in the complexified group

The configuration of a link (Core, `def:chain-pair`(iii)) at complex data is a gauged move
`(e^{ia₀𝓗}U^r)^g` of the gauge field of its centre, with `𝓗` in `𝔤^c` and `g` in `G^c`.  Hence its
values lie in `G^c` on every bond of the lattice, also outside the domain of the link, where the frame
of the next field of the chain has this configuration too.

## Main statements

* `DomainSeq.exists_minimiserAt_mem_complexified`: the values of the minimiser lie in `G^c`.

## References

* Core `def:chain-pair`, `thm:background-field`(ii), `lem:gauged-bound`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open AverageHolo RetainedVariational SequenceIndex SupportField WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The minimiser at complex data has its values in `G^c`** (Core, `thm:background-field`(ii),
`lem:gauged-bound`): there is `c > 0`, depending on `G`, `r` and `L` only, such that at a centre `Z`
which is a base of the background field on `W` with `a^v_0 ≤ c` and with `B₆ρ ≤ c`, and at data `𝖣` at
which the minimiser is defined, `U^{ax}_W(𝖣)(b) ∈ G^c` at every bond `b` of the lattice. -/
theorem exists_minimiserAt_mem_complexified {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ (G.carrier ≤ G.complexified → ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT}
      {R : ℕ} [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (W : Finset (Site S.size)), D.HasCollar W → ∀ (a₀v : ℝ) (Z : MinimiserCentre G S),
      0 ≤ a₀v → a₀v ≤ c → 0 ≤ Z.bound → Z.bound * Z.radius ≤ c →
      ∀ V : ComplexData N S, D.IsMinimiserAtDefined hG W a₀v Z V →
      ∀ (μ : Fin 4) (x : Site S.size), D.minimiserAt hG W Z V μ x ∈ G.complexified) := by
  obtain ⟨c₁, C, hc₁, -, hnear⟩ := exists_complexAxialMinimiser_near (G := G) hG L
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun _ {S} hS ↦ absurd S.L_pos (by omega)⟩
  refine ⟨min c₁ (regAvgSmallConst G r L), lt_min hc₁ (regAvgSmallConst_pos G hr.pos hL), ?_⟩
  intro hGc S hS hmT e he R _ D hRM W hW a₀v Z ha₀ hac hB₆ hBρ V hV μ x
  subst hS
  have hbase : D.IsSupportBackgroundBase hG W a₀v Z.data Z.field Z.radius Z.bound :=
    hV.isSupportBackgroundBase
  have hρ₀ : 0 ≤ Z.radius := (norm_nonneg _).trans hV.layerRows_mem.2
  -- the field of the centre is the minimiser at its own data, hence regular
  have hU₀ : restrict W Z.field ∈ regularFields D W hG a₀v := by
    obtain ⟨U, hU, hUe, -⟩ := hbase.exists_isMinimal_complexAxialMinimiser (V := Z.data) hr hRM ha₀
      (hac.trans (min_le_right _ _)) hW
      (by rw [← layerRows_toLayer, layerRows_self]; exact zero_mem_rowPolydisc hρ₀)
      (fun c ↦ by rw [mul_inv_cancel, Units.val_one, sub_self, norm_zero]; exact one_pos)
    rw [complexAxialMinimiser_base hbase] at hUe
    convert hU.1.1
    funext c
    exact Subtype.ext (hUe c c.2).symm
  have hg := (hnear rfl hmT D hRM W hW a₀v Z.radius Z.bound Z.data Z.field hbase a₀v ha₀
    (hac.trans (min_le_left _ _)) hU₀ _ hV.layerRows_mem (Z.bound * Z.radius)
    (mul_le_mul_of_nonneg_left hV.layerRows_mem.2 hB₆) (hBρ.trans (min_le_left _ _))).1
  have hA := hbase.complexAxialForm_mem_lieC hV.layerRows_mem
  rw [minimiserAt, complexAxialMinimiser, gaugedMove_eq_gauge]
  refine G.complexified.mul_mem (G.complexified.mul_mem (hg x).1 (G.complexified.mul_mem ?_
    (hGc (Z.field μ x).2))) (G.complexified.inv_mem (hg _).1)
  exact GaugeGroup.expU_I_smul_mem_complexified ((G.lieCSubmodule hG).smul_mem _ (hA μ x))

end CoreLean.WilsonLoop.DomainSeq

end
