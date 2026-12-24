module

public import CoreLean.UnitInverseReal
public import CoreLean.UnitFormLong

@[expose] public section

/-! # `lem:unit-inverse-walks`(i): the entries of an expansion and the sums over the bonds of `S`

BALABAN_CORE.tex, l. 10759–10763.

* `expansion_entry_le` (`eq:unit-entries`): at a quadruple admissible on `T^{(0)}` where a family with the constants
  `(B, p, δ)` is an expansion of `𝒦`, the entries of `𝒦` are at most `N_𝒟Ba_c^pe^{-δd(c₋, c'₋)}`: the terms whose first
  cube is far from `c₋` vanish at `c` (`entry_eq_zero_of_first`), the others are bounded by (W1) (`entry_le_of_family`,
  `d ≤ d_ω`), and the `b_ι` of the walks beginning near a point add up to at most `N_𝒟B` (`sum_point_le`); this is the
  argument of `trunc_entry_le_gen` without the truncation.
* `row_sum_le`: on a set `R` of bonds of the layers with at most `n_b` bonds at every first end,
  `Σ_{c' ∈ R}e^{-αδd(c₋, c'₋)} ≤ n_bc₁(α, δ)` for `RM ≥ r₁(α, δ)` (`eq:summation`, as `sum_bonds_le`);
* `sBond_fiber_le`: the bonds of `S` have at most four bonds at every first end (they lie on the layer `n` and are
  determined by the first end and the direction). -/

open scoped Matrix.Norms.L2Operator
open Set

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SmallFieldBlocks SFBounds
  BlockFormDirichlet.LayerBump

section Entries

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ}
  {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`eq:unit-entries`**: the entries of an operator with an expansion by a family with the constants `(B, p, δ)`
are at most `N_𝒟Ba_c^pe^{-δd(c₋, c'₋)}‖Z‖`. -/
theorem expansion_entry_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (Kop : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hexp : IsWalkExpansion K Φ Kop) (c c' : LBond S) (Z : Mat) :
    ‖entry Kop c c' Z‖ ≤
      countND RW * B * vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * S.dF (cm c) (cm c'))) * ‖Z‖ := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hsumall : Summable fun ι => K ι Φ := family_clm_summable hRM hδ hK Φ hΦ
  have hentry : entry Kop c c' Z = ∑' ι, entry (K ι Φ) c c' Z := by
    unfold entry
    rw [← (hexp (Pi.single c' Z)).tsum_eq, Pi.tsum_apply (clm_summable_apply hsumall (Pi.single c' Z))]
  rw [hentry]
  have ha : 0 < vectorBlockSpacing S (cm c) ^ p := zpow_pos (vectorBlockSpacing_pos S _) p
  set X0 := vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * S.dF (cm c) (cm c'))) * ‖Z‖ with hX0
  have hX00 : 0 ≤ X0 := mul_nonneg (mul_nonneg ha.le (Real.exp_pos _).le) (norm_nonneg Z)
  set PK := pointKeys hD (RW := RW) (cm c) with hPK
  have hterm : ∀ ι, ‖entry (K ι Φ) c c' Z‖ ≤ (if (ω ι).key ∈ PK then b ι else 0) * X0 := by
    intro ι
    have hadm : Admissible hD RW 𝔔 (ω ι).X Φ := hΦ.mono (Set.subset_univ _)
    by_cases hk : (ω ι).key ∈ PK
    · rw [if_pos hk]
      have h1 := entry_le_of_family hRM hK ι Φ hadm c c' Z
      have hdF := dF_le_dist (ω ι) (cm c) (cm c')
      have hexp' : Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) ≤ Real.exp (-(δ * S.dF (cm c) (cm c'))) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc ‖entry (K ι Φ) c c' Z‖
          ≤ b ι * vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := h1
        _ ≤ b ι * vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * S.dF (cm c) (cm c'))) * ‖Z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp' (mul_nonneg (hK.b_nonneg _) ha.le))
            (norm_nonneg Z)
        _ = b ι * X0 := by rw [hX0]; ring
    · rw [if_neg hk, zero_mul]
      have hnot : cm c ∉ enl (ω ι).first.1 ((ω ι).first.2 + 4) := fun h =>
        hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((ω ι).mem _ (ω ι).first_mem).1, h⟩)
      rw [entry_eq_zero_of_first hRM hK ι Φ hadm c c' Z hnot, norm_zero]
  have hsumb : Summable fun ι => b ι := b_summable hK
  have hind : Summable fun ι => (if (ω ι).key ∈ PK then b ι else 0) :=
    Summable.of_nonneg_of_le (fun ι => by split_ifs; exacts [hK.b_nonneg _, le_rfl])
      (fun ι => by split_ifs; exacts [le_rfl, hK.b_nonneg _]) hsumb
  have hnorms : Summable fun ι => ‖entry (K ι Φ) c c' Z‖ :=
    Summable.of_nonneg_of_le (fun ι => norm_nonneg _) hterm (hind.mul_right X0)
  have hindle : ∑' ι, (if (ω ι).key ∈ PK then b ι else 0) ≤ countND RW * B := by
    refine hind.tsum_le_of_sum_le fun u => ?_
    rw [← Finset.sum_filter]
    exact sum_point_le (hD := hD) hK hsep hB (cm c) (u.filter fun ι => (ω ι).key ∈ PK) (by
      intro ι hι
      exact (Finset.mem_filter.mp hι).2)
  calc ‖∑' ι, entry (K ι Φ) c c' Z‖ ≤ ∑' ι, ‖entry (K ι Φ) c c' Z‖ := norm_tsum_le_tsum_norm hnorms
    _ ≤ ∑' ι, (if (ω ι).key ∈ PK then b ι else 0) * X0 := hnorms.tsum_le_tsum hterm (hind.mul_right X0)
    _ = (∑' ι, (if (ω ι).key ∈ PK then b ι else 0)) * X0 := tsum_mul_right
    _ ≤ (countND RW * B) * X0 := mul_le_mul_of_nonneg_right hindle hX00
    _ = _ := by rw [hX0]; ring

end Entries

open Classical in
/-- **The row sums over a set of bonds** with at most `n_b` bonds at every first end:
`Σ_{c' ∈ R}e^{-αδd(c₋, c'₋)} ≤ n_bc₁(α, δ)` for `RM ≥ r₁(α, δ)`. -/
lemma row_sum_le (S : SeqDom) (R : Set (LBond S)) [Fintype R] (nb : ℕ)
    (hnb : ∀ y : Bp S, (Finset.univ.filter fun c : R => layerInitialCenter c.1 = y).card ≤ nb)
    {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hr : (S.toContSeq).r1 α δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (c : R) :
    ∑ c' : R, Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) (layerInitialCenter c'.1)) ≤
      nb * (S.toContSeq).c1 α δ := by
  have h1 : ∑ c' : R, Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) (layerInitialCenter c'.1)) =
      ∑ y : Bp S, ((Finset.univ.filter fun c' : R => layerInitialCenter c'.1 = y).card : ℝ) *
        Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun c' : R => layerInitialCenter c'.1) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl fun c' hc' => by rw [(Finset.mem_filter.mp hc').2], Finset.sum_const,
      nsmul_eq_mul]
  have h2 : ∑ y : Bp S, Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) y) ≤ (S.toContSeq).c1 α δ := by
    have h := S.summation_fine hα hδ hr (layerInitialCenter c.1).2
    rw [← Finset.sum_coe_sort (SmallFieldBlocks.detB S.toDomSeq)] at h
    refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) h
    unfold dB
    ring_nf
  rw [h1]
  calc _ ≤ ∑ y : Bp S, (nb : ℝ) * Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) y) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hnb y) (Real.exp_pos _).le
    _ = nb * ∑ y : Bp S, Real.exp (-(α * δ) * dB S (layerInitialCenter c.1) y) := by rw [Finset.mul_sum]
    _ ≤ nb * (S.toContSeq).c1 α δ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

open Classical in
/-- **At most four bonds of one scale at a first end**: on a set of bonds of the layers of one scale, a bond is
determined by its first end and its direction. -/
lemma fiber_card_le_four (S : SeqDom) (hRM : S.L ≤ S.R * S.L ^ S.mM) (R : Set (LBond S)) [Fintype R] (n : ℕ)
    (hR : ∀ c ∈ R, c.1.1 = n) (y : Bp S) :
    (Finset.univ.filter fun c : R => layerInitialCenter c.1 = y).card ≤ 4 := by
  have hinj : Set.InjOn (fun c : R => c.1.1.2.2) (Finset.univ.filter fun c : R => layerInitialCenter c.1 = y) := by
    intro c hc c' hc' he
    have hy : layerInitialCenter c.1 = layerInitialCenter c'.1 :=
      (Finset.mem_filter.1 hc).2.trans (Finset.mem_filter.1 hc').2.symm
    have hcm : initialFine S c.1 = initialFine S c'.1 := by
      rw [← layerInitialCenter_val S hRM, ← layerInitialCenter_val S hRM, hy]
    have hpt : c.1.1.2.1 = c'.1.1.2.1 := by
      rw [← ef_initialFine, ← ef_initialFine, hcm]
    have hsc : c.1.1.1 = c'.1.1.1 := (hR c.1 c.2).trans (hR c'.1 c'.2).symm
    exact Subtype.ext (Subtype.ext (Prod.ext hsc (Prod.ext hpt he)))
  calc (Finset.univ.filter fun c : R => layerInitialCenter c.1 = y).card
      ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
    _ = 4 := by simp

end WalkFamilies
end CoreLean

end
