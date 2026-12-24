module

public import CoreLean.ULPB
public import CoreLean.UnitInverseSums
public import CoreLean.BlockWalksTrunc

@[expose] public section

/-!
# `lem:unit-localised-positivity`: the entries of the partial sums

`eq:localised-entries` for the sums of the terms of a set `J` of indices whose walks lie in sets on which the quadruple
is admissible: the terms whose entry at `(c, c')` does not vanish have `c₋` in the cube `□̃_0^{r_0+4}` of the first cube
of their walk (`entry_eq_zero_of_first`), so that their first cubes and radii are among the `N_𝒟` keys of the point
`c₋` (`pointKeys`), and (W3) bounds the sum of their constants by `N_𝒟B` (`sum_point_le`).
* `partial_entry_gen`: a bound `b_ι X₀` of the entries of the terms gives `N_𝒟BX₀` for the sum;
* `partial_entry_le`: `‖(Σ_{ι ∈ J}𝒦_ι)[c, c']Z‖ ≤ N_𝒟Ba_{j(c)}^pe^{-δd(c₋, c'₋)}‖Z‖`;
* `dsq_exp_le`: `d²e^{-ad} ≤ (2/(ea))²` for `d ≥ 0`, `a > 0`.
-/

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SmallFieldBlocks SFBounds

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ}
  {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The entries of a partial sum** from a bound `b_ιX₀` of the entries of the terms with a key at `c₋`. -/
theorem partial_entry_gen (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (J : Set I) (Φ : Quad S N)
    (hΦ : ∀ ι ∈ J, Admissible hD RW 𝔔 (ω ι).X Φ) (c c' : LBond S) (Z : Mat) {X0 : ℝ} (hX0 : 0 ≤ X0)
    (hterm : ∀ ι ∈ J, (ω ι).key ∈ pointKeys hD (cm c) → ‖entry (K ι Φ) c c' Z‖ ≤ b ι * X0) :
    ‖entry (∑' ι : J, K ι.1 Φ) c c' Z‖ ≤ countND RW * B * X0 := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hs : Summable fun ι : J => K ι.1 Φ := family_clm_summable_sub hRM hδ hK Φ J hΦ
  have hentry : entry (∑' ι : J, K ι.1 Φ) c c' Z = ∑' ι : J, entry (K ι.1 Φ) c c' Z := by
    unfold entry
    rw [clm_tsum_apply hs, Pi.tsum_apply (clm_summable_apply hs (Pi.single c' Z))]
  rw [hentry]
  set PK := pointKeys hD (RW := RW) (cm c) with hPK
  have hterm' : ∀ ι : J, ‖entry (K ι.1 Φ) c c' Z‖ ≤ (if (ω ι.1).key ∈ PK then b ι.1 else 0) * X0 := by
    intro ι
    by_cases hk : (ω ι.1).key ∈ PK
    · simp only [hk, ↓reduceIte]; exact hterm ι.1 ι.2 hk
    · simp only [hk, ↓reduceIte, zero_mul]
      have hnot : cm c ∉ enl (ω ι.1).first.1 ((ω ι.1).first.2 + 4) := fun h =>
        hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((ω ι.1).mem _ (ω ι.1).first_mem).1, h⟩)
      rw [entry_eq_zero_of_first hRM hK ι.1 Φ (hΦ ι.1 ι.2) c c' Z hnot, norm_zero]
  have hsumb : Summable fun ι : J => b ι.1 := (b_summable hK).subtype (· ∈ J)
  have hind : Summable fun ι : J => (if (ω ι.1).key ∈ PK then b ι.1 else 0) :=
    Summable.of_nonneg_of_le (fun ι => by split_ifs; exacts [hK.b_nonneg _, le_rfl])
      (fun ι => by split_ifs; exacts [le_rfl, hK.b_nonneg _]) hsumb
  have hnorms : Summable fun ι : J => ‖entry (K ι.1 Φ) c c' Z‖ :=
    Summable.of_nonneg_of_le (fun ι => norm_nonneg _) hterm' (hind.mul_right X0)
  have hindle : ∑' ι : J, (if (ω ι.1).key ∈ PK then b ι.1 else 0) ≤ countND RW * B := by
    refine hind.tsum_le_of_sum_le fun u => ?_
    rw [← Finset.sum_filter]
    have h := sum_point_le (hD := hD) hK hsep hB (cm c) ((u.filter fun ι : J => (ω ι.1).key ∈ PK).map
      (Function.Embedding.subtype _)) (by
        intro ι hι
        obtain ⟨ι', hι', rfl⟩ := Finset.mem_map.mp hι
        exact (Finset.mem_filter.mp hι').2)
    rwa [Finset.sum_map] at h
  calc ‖∑' ι : J, entry (K ι.1 Φ) c c' Z‖ ≤ ∑' ι : J, ‖entry (K ι.1 Φ) c c' Z‖ := norm_tsum_le_tsum_norm hnorms
    _ ≤ ∑' ι : J, (if (ω ι.1).key ∈ PK then b ι.1 else 0) * X0 := hnorms.tsum_le_tsum hterm' (hind.mul_right X0)
    _ = (∑' ι : J, (if (ω ι.1).key ∈ PK then b ι.1 else 0)) * X0 := tsum_mul_right
    _ ≤ (countND RW * B) * X0 := mul_le_mul_of_nonneg_right hindle hX0

/-- **`eq:localised-entries`** for a partial sum. -/
theorem partial_entry_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (J : Set I) (Φ : Quad S N)
    (hΦ : ∀ ι ∈ J, Admissible hD RW 𝔔 (ω ι).X Φ) (c c' : LBond S) (Z : Mat) :
    ‖entry (∑' ι : J, K ι.1 Φ) c c' Z‖ ≤
      countND RW * B * (vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * S.dF (cm c) (cm c'))) * ‖Z‖) := by
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have ha : 0 < vectorBlockSpacing S (cm c) ^ p := zpow_pos (vectorBlockSpacing_pos S _) p
  refine partial_entry_gen hsep hδ hB hK J Φ hΦ c c' Z
    (mul_nonneg (mul_nonneg ha.le (Real.exp_pos _).le) (norm_nonneg Z)) fun ι hι _ => ?_
  have h1 := entry_le_of_family hRM hK ι Φ (hΦ ι hι) c c' Z
  have hdF := dF_le_dist (ω ι) (cm c) (cm c')
  have hexp' : Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) ≤ Real.exp (-(δ * S.dF (cm c) (cm c'))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖entry (K ι Φ) c c' Z‖
      ≤ b ι * vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * (ω ι).dist (cm c) (cm c'))) * ‖Z‖ := h1
    _ ≤ b ι * vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * S.dF (cm c) (cm c'))) * ‖Z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp' (mul_nonneg (hK.b_nonneg _) ha.le))
        (norm_nonneg Z)
    _ = b ι * (vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * S.dF (cm c) (cm c'))) * ‖Z‖) := by ring

omit [NeZero N] in
/-- `d²e^{-ad} ≤ (2/(ea))²` for `d ≥ 0` and `a > 0`. -/
lemma dsq_exp_le {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) : d ^ 2 * Real.exp (-(a * d)) ≤ (2 / (Real.exp 1 * a)) ^ 2 := by
  -- `e·t ≤ e^t` at `t = ad/2`
  have ht : Real.exp 1 * (a * d / 2) ≤ Real.exp (a * d / 2) := by
    have h := Real.add_one_le_exp (a * d / 2 - 1)
    rw [show a * d / 2 - 1 + 1 = a * d / 2 by ring] at h
    have e : Real.exp (a * d / 2 - 1) = Real.exp (a * d / 2) / Real.exp 1 := by rw [Real.exp_sub]
    rw [e, le_div_iff₀ (Real.exp_pos 1)] at h
    linarith
  have he1 := Real.exp_pos 1
  have hexp2 : Real.exp (-(a * d)) = (Real.exp (a * d / 2))⁻¹ ^ 2 := by
    rw [inv_pow, ← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
  rw [hexp2]
  have hpos := Real.exp_pos (a * d / 2)
  have h1 : d * (Real.exp (a * d / 2))⁻¹ ≤ 2 / (Real.exp 1 * a) := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (mul_pos he1 ha)]
    nlinarith
  have h0 : 0 ≤ d * (Real.exp (a * d / 2))⁻¹ := mul_nonneg hd (inv_nonneg.2 hpos.le)
  calc d ^ 2 * (Real.exp (a * d / 2))⁻¹ ^ 2 = (d * (Real.exp (a * d / 2))⁻¹) ^ 2 := by ring
    _ ≤ (2 / (Real.exp 1 * a)) ^ 2 := pow_le_pow_left₀ h0 h1 2

end WalkFamilies
end CoreLean
