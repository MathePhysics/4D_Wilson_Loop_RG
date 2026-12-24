module

public import CoreLean.BlockWalksII
public import CoreLean.BlockWalksLong

@[expose] public section

/-! # `lem:block-walks`(ii): the bound `eq:block-truncation`

BALABAN_CORE.tex, l. 10240, 10253. For a family `(𝒦_ι)` of terms on the data with walks of the radii `0`, an expansion
`K = Σ_ι𝒦_ι` at a quadruple admissible on `T^{(0)}`, `□ ∈ 𝒟_j`, `𝐁_□ = {c | c₋ ∈ □̃⁰}` and `I_□ = {ι | X(ω(ι)) ⊂ □̃^{32L}}`:
`E_□ = 1_□K1_□ - 1_□(Σ_{I_□}𝒦_ι)1_□ = 1_□(Σ_{ι ∉ I_□}𝒦_ι)1_□` (the series converges in the operator norm), and for
`c, c' ∈ 𝐁_□` each of its terms has the entry at most `b_ιa_c^pe^{-δd_{ω(ι)}(c₋, c'₋)}‖Z‖` (`entry_le_of_family`), with
`d_{ω(ι)}(c₋, c'₋) ≥ max{22M_w, d(c₋, c'₋)}` (`long_dist_ge`, `dF_le_dist`), and vanishes unless `c₋ ∈ □̃_0^4` for the first
cube `□_0` of `ω(ι)` ((W1), `entry_eq_zero_of_first`); the keys of these first cubes are at most `N_𝒟`
(`card_pointKeys_le`), and (W3) at each key gives `Σb_ι ≤ N_𝒟B` (`sum_point_le`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Trunc

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ}
  {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

open Classical in
/-- **(W3) summed over the keys of the enlarged cubes containing a site**: `Σ_{ι ∈ T}b_ι ≤ N_𝒟B`. -/
lemma sum_point_le (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hB : 0 ≤ B) (x : Site (SequenceAverages.N0 S)) (T : Finset I)
    (hT : ∀ ι ∈ T, (ω ι).key ∈ pointKeys hD x) : ∑ ι ∈ T, b ι ≤ countND RW * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ι => (ω ι).key) (t := pointKeys hD x) hT]
  have hBk : ∀ k : Cube S hM hR × Fin (RW + 1), ∑ ι ∈ T with (ω ι).key = k, b ι ≤ B := by
    intro k
    refine hK.majorant k.1 k.2 _ fun ι hι => ?_
    have hk := (Finset.mem_filter.mp hι).2
    simp only [RWalk.key] at hk
    rw [← hk]
  calc ∑ k ∈ pointKeys hD x, ∑ ι ∈ T with (ω ι).key = k, b ι ≤ ∑ _k ∈ pointKeys hD x, B :=
        Finset.sum_le_sum fun k _ => hBk k
    _ = (pointKeys hD x).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ countND RW * B := mul_le_mul_of_nonneg_right (card_pointKeys_le hsep x) hB

open Classical in
/-- **The entries vanish off the first cube**: `𝒦_ι[c, c'] = 0` unless `c₋ ∈ □̃_0^{r_0+4}`. -/
lemma entry_eq_zero_of_first (hRM : S.L ≤ S.R * S.L ^ S.mM)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (ι : I) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) (c c' : LBond S) (Z : Mat)
    (hc : cm c ∉ enl (ω ι).first.1 ((ω ι).first.2 + 4)) : entry (K ι Φ) c c' Z = 0 := by
  have h0 := hK.vanishes_first ι Φ hΦ (Pi.single c' Z) (layerInitialCenter c)
    (by rw [layerInitialCenter_val S hRM c]; exact hc)
  have h1 : ‖entry (K ι Φ) c c' Z‖ ≤
      (dataKind (N := N) S).blk Φ.U (K ι Φ (Pi.single c' Z)) (layerInitialCenter c) :=
    le_dataKind_blk S Φ.U _ rfl
  rw [h0] at h1
  exact norm_le_zero_iff.mp h1

open Classical in
/-- **`eq:block-truncation`**: the entries of `1_□K1_□ - 1_□(Σ_{I_□}𝒦_ι)1_□` at `c, c' ∈ 𝐁_□` are at most
`N_𝒟Ba_c^pe^{-11δM_w}e^{-δd(c₋, c'₋)/2}‖Z‖`. -/
theorem trunc_entry_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) (hrad : ∀ ι, ∀ c ∈ (ω ι).cubes, c.2 = 0)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (Kop : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hexp : IsWalkExpansion K Φ Kop) (c c' : LBond S) (hc : cm c ∈ enl q 0) (hc' : cm c' ∈ enl q 0) (Z : Mat) :
    ‖entry ((restrBonds {c | cm c ∈ enl q 0}).comp (Kop.comp (restrBonds {c | cm c ∈ enl q 0})) -
      (restrBonds {c | cm c ∈ enl q 0}).comp ((∑' t : {ι | (ω ι).X ⊆ enl q (32 * S.L)}, K t.1 Φ).comp
        (restrBonds {c | cm c ∈ enl q 0}))) c c' Z‖ ≤
      countND RW * B * vectorBlockSpacing S (cm c) ^ p * Real.exp (-(11 * δ * (S.L : ℝ) ^ S.mM)) *
        Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) * ‖Z‖ := by
  set Bq : Set (LBond S) := {c | cm c ∈ enl q 0} with hBq
  set Iq : Set I := {ι | (ω ι).X ⊆ enl q (32 * S.L)} with hIq
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R := by exact_mod_cast hsep
  have hsumall : Summable fun ι => K ι Φ := family_clm_summable hRM hδ hK Φ hΦ
  have hs1 : Summable fun t : Iq => K t.1 Φ := hsumall.subtype (· ∈ Iq)
  have hs2 : Summable fun t : (Iqᶜ : Set I) => K t.1 Φ := hsumall.subtype (· ∈ Iqᶜ)
  -- `K = Σ_{I_□} + Σ_{∉ I_□}`
  have hKop : Kop = (∑' t : Iq, K t.1 Φ) + ∑' t : (Iqᶜ : Set I), K t.1 Φ := by
    rw [Summable.tsum_add_tsum_compl (f := fun ι => K ι Φ) (s := Iq) hs1 hs2]
    ext1 f
    rw [clm_tsum_apply hsumall]
    exact ((hexp f).tsum_eq).symm
  have hEq : (restrBonds Bq).comp (Kop.comp (restrBonds Bq)) -
      (restrBonds Bq).comp ((∑' t : Iq, K t.1 Φ).comp (restrBonds Bq)) =
      (restrBonds Bq).comp ((∑' t : (Iqᶜ : Set I), K t.1 Φ).comp (restrBonds Bq)) := by
    rw [hKop, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, add_sub_cancel_left]
  rw [hEq]
  -- the entry as a series of the entries of the terms
  have hsingle : restrBonds Bq (Pi.single c' Z) = Pi.single c' Z := by
    funext c''
    rw [restr_apply]
    split_ifs with h
    · rfl
    · have hne : c'' ≠ c' := fun he => h (he ▸ hc')
      rw [Pi.single_eq_of_ne hne]
  have hentry : entry ((restrBonds Bq).comp ((∑' t : (Iqᶜ : Set I), K t.1 Φ).comp (restrBonds Bq))) c c' Z =
      ∑' t : (Iqᶜ : Set I), entry (K t.1 Φ) c c' Z := by
    unfold entry
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hsingle, restr_apply,
      if_pos (show c ∈ Bq from hc),
      clm_tsum_apply hs2, Pi.tsum_apply (clm_summable_apply hs2 (Pi.single c' Z))]
  rw [hentry]
  -- the bound of each term
  have ha : 0 < vectorBlockSpacing S (cm c) ^ p := zpow_pos (vectorBlockSpacing_pos S _) p
  set X0 := vectorBlockSpacing S (cm c) ^ p * Real.exp (-(11 * δ * (S.L : ℝ) ^ S.mM)) *
    Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) * ‖Z‖ with hX0
  have hX00 : 0 ≤ X0 :=
    mul_nonneg (mul_nonneg (mul_nonneg ha.le (Real.exp_pos _).le) (Real.exp_pos _).le) (norm_nonneg Z)
  set PK := pointKeys hD (RW := RW) (cm c) with hPK
  have hterm : ∀ t : (Iqᶜ : Set I),
      ‖entry (K t.1 Φ) c c' Z‖ ≤ (if (ω t.1).key ∈ PK then b t.1 else 0) * X0 := by
    intro t
    have hadm : Admissible hD RW 𝔔 (ω t.1).X Φ := hΦ.mono (Set.subset_univ _)
    by_cases hk : (ω t.1).key ∈ PK
    · rw [if_pos hk]
      have h1 := entry_le_of_family hRM hK t.1 Φ hadm c c' Z
      have hlong := long_dist_ge (hD := hD) hsepR hq (ω t.1) (hrad t.1) t.2 hc hc'
      have hdF := dF_le_dist (ω t.1) (cm c) (cm c')
      have hexp' : Real.exp (-(δ * (ω t.1).dist (cm c) (cm c'))) ≤
          Real.exp (-(11 * δ * (S.L : ℝ) ^ S.mM)) * Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have e1 := mul_le_mul_of_nonneg_left hlong hδ
        have e2 := mul_le_mul_of_nonneg_left hdF hδ
        linarith
      calc ‖entry (K t.1 Φ) c c' Z‖
          ≤ b t.1 * vectorBlockSpacing S (cm c) ^ p * Real.exp (-(δ * (ω t.1).dist (cm c) (cm c'))) * ‖Z‖ := h1
        _ ≤ b t.1 * vectorBlockSpacing S (cm c) ^ p * (Real.exp (-(11 * δ * (S.L : ℝ) ^ S.mM)) *
            Real.exp (-(δ / 2 * S.dF (cm c) (cm c')))) * ‖Z‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp' (mul_nonneg (hK.b_nonneg _) ha.le))
            (norm_nonneg Z)
        _ = b t.1 * X0 := by rw [hX0]; ring
    · rw [if_neg hk, zero_mul]
      have hnot : cm c ∉ enl (ω t.1).first.1 ((ω t.1).first.2 + 4) := fun h =>
        hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((ω t.1).mem _ (ω t.1).first_mem).1, h⟩)
      rw [entry_eq_zero_of_first hRM hK t.1 Φ hadm c c' Z hnot, norm_zero]
  -- the sum over the keys
  have hsumb : Summable fun t : (Iqᶜ : Set I) => b t.1 := (b_summable hK).subtype (· ∈ Iqᶜ)
  have hind : Summable fun t : (Iqᶜ : Set I) => (if (ω t.1).key ∈ PK then b t.1 else 0) :=
    Summable.of_nonneg_of_le (fun t => by split_ifs; exacts [hK.b_nonneg _, le_rfl])
      (fun t => by split_ifs; exacts [le_rfl, hK.b_nonneg _]) hsumb
  have hnorms : Summable fun t : (Iqᶜ : Set I) => ‖entry (K t.1 Φ) c c' Z‖ :=
    Summable.of_nonneg_of_le (fun t => norm_nonneg _) hterm (hind.mul_right X0)
  have hindle : ∑' t : (Iqᶜ : Set I), (if (ω t.1).key ∈ PK then b t.1 else 0) ≤ countND RW * B := by
    refine hind.tsum_le_of_sum_le fun u => ?_
    rw [← Finset.sum_filter]
    have h := sum_point_le (hD := hD) hK hsep hB (cm c)
      ((u.filter fun t => (ω t.1).key ∈ PK).map (Function.Embedding.subtype _)) (by
        intro ι hι
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hι
        exact (Finset.mem_filter.mp ht).2)
    rwa [Finset.sum_map] at h
  calc ‖∑' t : (Iqᶜ : Set I), entry (K t.1 Φ) c c' Z‖ ≤ ∑' t : (Iqᶜ : Set I), ‖entry (K t.1 Φ) c c' Z‖ :=
        norm_tsum_le_tsum_norm hnorms
    _ ≤ ∑' t : (Iqᶜ : Set I), (if (ω t.1).key ∈ PK then b t.1 else 0) * X0 :=
        hnorms.tsum_le_tsum hterm (hind.mul_right X0)
    _ = (∑' t : (Iqᶜ : Set I), (if (ω t.1).key ∈ PK then b t.1 else 0)) * X0 := tsum_mul_right
    _ ≤ (countND RW * B) * X0 := mul_le_mul_of_nonneg_right hindle hX00
    _ = _ := by rw [hX0]; ring

end Trunc

end WalkFamilies
end CoreLean

end
