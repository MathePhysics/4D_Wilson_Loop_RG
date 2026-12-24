module

public import CoreLean.BlockWalksTrunc

@[expose] public section

/-! # `lem:unit-form-walks`(ii): the terms left out are long

BALABAN_CORE.tex, proof of `lem:unit-form-walks`, "The terms left out are long" and "The bound `eq:unit-truncation`".
The walks have the radii `0` and `R_X`, and the cut-off is `□̃^K`, `K ≥ 11L + 2(R_X + 10)`. The argument is the
triangle inequality of the core, for a cube `□` whose index is at least that of every cube of the walks (in the walk
sequence of a step every cube has the index at most `n`, and `□ ∈ 𝒟_n`): a cube `□_l` of the walk with a point of
`□̃_l^{r_l+9}` outside `□̃^K` has the side `2(r_l + 10)M_wa_{j_l} ≤ 2(R_X + 10)M_wa_j`, so that `□̃_l^{r_l+9}` lies outside
`□̃^{11L}` (`far_of_long_le`), and a path from `□̃⁰` through it has the weighted length at least `22M_w`
(`dF_exit_ge`, `long_dist_ge_le`).

* `trunc_entry_le_gen`: `eq:block-truncation` (`trunc_entry_le`) for a set `s` of indices whose complement consists of
  long terms (`d_{ω(ι)}(c₋, c'₋) ≥ 22M_w`). -/

open scoped Matrix.Norms.L2Operator
open Set

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity SmallFieldBlocks SFBounds
  BlockFormDirichlet.LayerBump

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)

omit hD in
/-- **A far cube of a long walk, for a cube of a smaller index**: if `j_p ≤ j_q` and `□̃_p^{r+9}` has a point outside
`□̃_q^K`, `K ≥ 11L + 2(r + 10)`, then `□̃_p^{r+9}` lies outside `□̃_q^{11L}`. -/
lemma far_of_long_le {q p : Cube S hM hR} (hpq : (p.1 : ℕ) ≤ q.1) {r K : ℕ} (hK : 11 * S.L + 2 * (r + 10) ≤ K)
    {w₀ z : Fine} (hw₀ : w₀ ∈ enl p (r + 9)) (hw₀' : w₀ ∉ enl q K) (hz : z ∈ enl p (r + 9)) :
    (((11 * S.L : ℕ) : ℝ) + 1) * sM S q.1 < dist (S.ef z) (cubeC hM hR (q := q)) := by
  have hsq := sM_pos (S := S) q.1
  have hsp := sM_pos (S := S) p.1
  have dz : dist (S.ef z) (cubeC hM hR (q := p)) ≤ (((r + 9 : ℕ) : ℝ) + 1) * sM S p.1 := hz
  have dw : dist (S.ef w₀) (cubeC hM hR (q := p)) ≤ (((r + 9 : ℕ) : ℝ) + 1) * sM S p.1 := hw₀
  have dw' : (((K : ℕ) : ℝ) + 1) * sM S q.1 < dist (S.ef w₀) (cubeC hM hR (q := q)) := not_le.mp hw₀'
  have hzw : dist (S.ef w₀) (cubeC hM hR (q := q)) ≤
      dist (S.ef z) (cubeC hM hR (q := q)) + (dist (S.ef z) (cubeC hM hR (q := p)) +
        dist (S.ef w₀) (cubeC hM hR (q := p))) := by
    have h1 := dist_triangle (S.ef w₀) (S.ef z) (cubeC hM hR (q := q))
    have h2 := dist_triangle_right (S.ef w₀) (S.ef z) (cubeC hM hR (q := p))
    linarith
  -- `M_wa_{j_p} ≤ M_wa_{j_q}`
  have hs : sM S p.1 ≤ sM S q.1 := sM_mono hpq
  have hr0 : (0 : ℝ) ≤ ((r + 9 : ℕ) : ℝ) + 1 := by positivity
  have h1 : (((r + 9 : ℕ) : ℝ) + 1) * sM S p.1 ≤ (((r + 9 : ℕ) : ℝ) + 1) * sM S q.1 :=
    mul_le_mul_of_nonneg_left hs hr0
  have hK' : ((11 * S.L : ℕ) : ℝ) + 2 * (((r + 9 : ℕ) : ℝ) + 1) ≤ ((K : ℕ) : ℝ) := by
    have : ((11 * S.L + 2 * (r + 10) : ℕ) : ℝ) ≤ ((K : ℕ) : ℝ) := by exact_mod_cast hK
    push_cast at this ⊢
    linarith
  have h2 : (((11 * S.L : ℕ) : ℝ) + 2 * (((r + 9 : ℕ) : ℝ) + 1)) * sM S q.1 ≤ ((K : ℕ) : ℝ) * sM S q.1 :=
    mul_le_mul_of_nonneg_right hK' hsq.le
  nlinarith

include hD in
/-- **The terms left out are long**: a walk whose cubes have the radii at most `R_X` and the indices at most that of
`□`, with `X(ω) ⊄ □̃^K`, `K ≥ 11L + 2(R_X + 10)`, has `d_ω(y, y') ≥ 22M_w` for `y, y' ∈ □̃⁰`. -/
theorem long_dist_ge_le (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (ω : RWalk hD RW) {RX K : ℕ} (hrad : ∀ c ∈ ω.cubes, c.2 ≤ RX)
    (hidx : ∀ c ∈ ω.cubes, (c.1.1 : ℕ) ≤ q.1) (hK : 11 * S.L + 2 * (RX + 10) ≤ K) (hlong : ¬ ω.X ⊆ enl q K)
    {y y' : Fine} (hy : y ∈ enl q 0) (hy' : y' ∈ enl q 0) :
    22 * (S.L : ℝ) ^ S.mM ≤ ω.dist y y' := by
  obtain ⟨w₀, hw₀X, hw₀n⟩ := Set.not_subset.1 hlong
  simp only [RWalk.X, Set.mem_iUnion] at hw₀X
  obtain ⟨c, hc, hw₀c⟩ := hw₀X
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hc
  have hKr : 11 * S.L + 2 * ((ω.cubes[l]).2 + 10) ≤ K := by
    have := hrad _ hc
    omega
  have h := dist_ge_of_far_cube ω y y' hl (D := 11 * (S.L : ℝ) ^ S.mM) fun z hz => by
    have hfar := far_of_long_le (hidx _ hc) hKr hw₀c hw₀n hz
    exact ⟨dF_exit_ge (hD := hD) hsepR hq hy hfar, by rw [S.dF_comm]; exact dF_exit_ge (hD := hD) hsepR hq hy' hfar⟩
  linarith

section Trunc

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ}
  {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`eq:unit-truncation`** (as `eq:block-truncation`, `trunc_entry_le`): for a set `s` of indices such that the
terms outside `s` are long between `c₋` and `c'₋` (`d_{ω(ι)}(c₋, c'₋) ≥ 22M_w`), the entries of
`1_□K1_□ - 1_□(Σ_s𝒦_ι)1_□` at `c, c' ∈ 𝐁_□` are at most `N_𝒟Ba_c^pe^{-11δM_w}e^{-δd(c₋, c'₋)/2}‖Z‖`. -/
theorem trunc_entry_le_gen (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B p δ ω b K) {q : Cube S hM hR} (s : Set I) (Φ : Quad S N)
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (Kop : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hexp : IsWalkExpansion K Φ Kop) (c c' : LBond S) (hc : cm c ∈ enl q 0) (hc' : cm c' ∈ enl q 0)
    (hlong : ∀ ι, ι ∉ s → 22 * (S.L : ℝ) ^ S.mM ≤ (ω ι).dist (cm c) (cm c')) (Z : Mat) :
    ‖entry ((restrBonds {c | cm c ∈ enl q 0}).comp (Kop.comp (restrBonds {c | cm c ∈ enl q 0})) -
      (restrBonds {c | cm c ∈ enl q 0}).comp ((∑' t : s, K t.1 Φ).comp
        (restrBonds {c | cm c ∈ enl q 0}))) c c' Z‖ ≤
      countND RW * B * vectorBlockSpacing S (cm c) ^ p * Real.exp (-(11 * δ * (S.L : ℝ) ^ S.mM)) *
        Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) * ‖Z‖ := by
  set Bq : Set (LBond S) := {c | cm c ∈ enl q 0} with hBq
  have hRM : S.L ≤ S.R * S.L ^ S.mM := L_le_RM hR
  have hsumall : Summable fun ι => K ι Φ := family_clm_summable hRM hδ hK Φ hΦ
  have hs1 : Summable fun t : s => K t.1 Φ := hsumall.subtype (· ∈ s)
  have hs2 : Summable fun t : (sᶜ : Set I) => K t.1 Φ := hsumall.subtype (· ∈ sᶜ)
  -- `K = Σ_s + Σ_{∉ s}`
  have hKop : Kop = (∑' t : s, K t.1 Φ) + ∑' t : (sᶜ : Set I), K t.1 Φ := by
    rw [Summable.tsum_add_tsum_compl (f := fun ι => K ι Φ) (s := s) hs1 hs2]
    ext1 f
    rw [clm_tsum_apply hsumall]
    exact ((hexp f).tsum_eq).symm
  have hEq : (restrBonds Bq).comp (Kop.comp (restrBonds Bq)) -
      (restrBonds Bq).comp ((∑' t : s, K t.1 Φ).comp (restrBonds Bq)) =
      (restrBonds Bq).comp ((∑' t : (sᶜ : Set I), K t.1 Φ).comp (restrBonds Bq)) := by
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
  have hentry : entry ((restrBonds Bq).comp ((∑' t : (sᶜ : Set I), K t.1 Φ).comp (restrBonds Bq))) c c' Z =
      ∑' t : (sᶜ : Set I), entry (K t.1 Φ) c c' Z := by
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
  have hterm : ∀ t : (sᶜ : Set I),
      ‖entry (K t.1 Φ) c c' Z‖ ≤ (if (ω t.1).key ∈ PK then b t.1 else 0) * X0 := by
    intro t
    have hadm : Admissible hD RW 𝔔 (ω t.1).X Φ := hΦ.mono (Set.subset_univ _)
    by_cases hk : (ω t.1).key ∈ PK
    · rw [if_pos hk]
      have h1 := entry_le_of_family hRM hK t.1 Φ hadm c c' Z
      have hl := hlong t.1 t.2
      have hdF := dF_le_dist (ω t.1) (cm c) (cm c')
      have hexp' : Real.exp (-(δ * (ω t.1).dist (cm c) (cm c'))) ≤
          Real.exp (-(11 * δ * (S.L : ℝ) ^ S.mM)) * Real.exp (-(δ / 2 * S.dF (cm c) (cm c'))) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have e1 := mul_le_mul_of_nonneg_left hl hδ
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
  have hsumb : Summable fun t : (sᶜ : Set I) => b t.1 := (b_summable hK).subtype (· ∈ sᶜ)
  have hind : Summable fun t : (sᶜ : Set I) => (if (ω t.1).key ∈ PK then b t.1 else 0) :=
    Summable.of_nonneg_of_le (fun t => by split_ifs; exacts [hK.b_nonneg _, le_rfl])
      (fun t => by split_ifs; exacts [le_rfl, hK.b_nonneg _]) hsumb
  have hnorms : Summable fun t : (sᶜ : Set I) => ‖entry (K t.1 Φ) c c' Z‖ :=
    Summable.of_nonneg_of_le (fun t => norm_nonneg _) hterm (hind.mul_right X0)
  have hindle : ∑' t : (sᶜ : Set I), (if (ω t.1).key ∈ PK then b t.1 else 0) ≤ countND RW * B := by
    refine hind.tsum_le_of_sum_le fun u => ?_
    rw [← Finset.sum_filter]
    have h := sum_point_le (hD := hD) hK hsep hB (cm c)
      ((u.filter fun t => (ω t.1).key ∈ PK).map (Function.Embedding.subtype _)) (by
        intro ι hι
        obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hι
        exact (Finset.mem_filter.mp ht).2)
    rwa [Finset.sum_map] at h
  calc ‖∑' t : (sᶜ : Set I), entry (K t.1 Φ) c c' Z‖ ≤ ∑' t : (sᶜ : Set I), ‖entry (K t.1 Φ) c c' Z‖ :=
        norm_tsum_le_tsum_norm hnorms
    _ ≤ ∑' t : (sᶜ : Set I), (if (ω t.1).key ∈ PK then b t.1 else 0) * X0 :=
        hnorms.tsum_le_tsum hterm (hind.mul_right X0)
    _ = (∑' t : (sᶜ : Set I), (if (ω t.1).key ∈ PK then b t.1 else 0)) * X0 := tsum_mul_right
    _ ≤ (countND RW * B) * X0 := mul_le_mul_of_nonneg_right hindle hX00
    _ = _ := by rw [hX0]; ring

end Trunc

end WalkFamilies
end CoreLean

end
