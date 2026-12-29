module

public import CoreLean.WilsonLoop.Core.CutStationaryTest
public import CoreLean.WilsonLoop.Core.LayerRegion

/-!
# The first variation of the action of the plaquettes which meet a region

Let `U` be a stationary field and `I` a region with a collar in one layer.  For a form `K` whose
linearised averages vanish at the bonds of the layers with a block which meets `I`, the first
variation of the action of the plaquettes with a corner in `I` is bounded by the plaquettes of `U`
near `I` with *no* corner in `I`.

This is the first order of Step A of `prop:wilson-local-complex`: `I` is the first neighbourhood of
the old region, on whose plaquettes the test function of the box gives nothing.

## Main definitions

* `CoreLean.RetainedVariational.meetWeight`: the weight `1` on the plaquettes with a corner in a
  set.

## Main statements

* `CoreLean.RetainedVariational.exists_norm_fderiv_plaquetteActionOn_meetWeight_le`.

## References

* Core, `prop:wilson-local-complex` (Step A).
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.RetainedVariational

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds SFComponents SequenceIndex SequenceAverages
  BlockFormDirichlet BlockFormDirichlet.LayerBump LatticePaths BlockHolonomies SequenceOperators
  WilsonLoop PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

open Classical in
/-- The weight `1` on the plaquettes with a corner in the set `I`, `0` on the others. -/
def meetWeight {n : ℕ} (I : Set (Site n)) (p : Site n × Fin 4 × Fin 4) : ℝ :=
  if PlaqIn Iᶜ p.2.1 p.2.2 p.1 then 0 else 1

theorem meetWeight_mem_Icc {n : ℕ} (I : Set (Site n)) (p : Site n × Fin 4 × Fin 4) :
    meetWeight I p ∈ Set.Icc (0 : ℝ) 1 := by
  unfold meetWeight
  split_ifs <;> simp

theorem meetWeight_ne_one_iff {n : ℕ} {I : Set (Site n)} {p : Site n × Fin 4 × Fin 4} :
    meetWeight I p ≠ 1 ↔ PlaqIn Iᶜ p.2.1 p.2.2 p.1 := by
  unfold meetWeight
  split_ifs with h <;> simp [h]

theorem meetWeight_ne_zero_iff {n : ℕ} {I : Set (Site n)} {p : Site n × Fin 4 × Fin 4} :
    meetWeight I p ≠ 0 ↔ ¬PlaqIn Iᶜ p.2.1 p.2.2 p.1 := by
  unfold meetWeight
  split_ifs with h <;> simp [h]

/-- **The first variation of the action of the plaquettes which meet a region** (Core,
`prop:wilson-local-complex`, Step A).  Let `U` be a stationary field on the support `W` with
plaquettes of at most `α (a₀/a_i)²` in the layers, `α ≤ δ`, and `I` a region with a collar in the
layer `j`.  Let the plaquettes of `U` within `10 a_j` of `I` with no corner in `I` be at most
`ε (a₀/a_j)²`.  Let `K` be a form with values in `𝔤` whose linearised averages vanish at every bond
of the layers with a site of `I` in its blocks, and which is at most `κ` in the unit `a_j` at the
sites outside `I` within `10 a_j` of `I`.  Then the first variation in the direction `K` of the
action of the plaquettes with a corner in `I` satisfies

`|D A_I(U)[K]| ≤ C ε κ (a₀/a_j)⁴ |{x ∉ I : dist(x, I) ≤ 10 a_j}|`.

The region may contain sites of the layers `i < j`.  The plaquettes with a corner in `I` enter
through `α` only, and `K` in `I` does not enter.  The numbers `δ > 0` and `C` depend on
`L` and `G` only. -/
theorem exists_norm_fderiv_plaquetteActionOn_meetWeight_le [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ δ > 0, ∃ C ≥ 0, ∀ S : SeqDom, S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W : Finset (Site (SequenceAverages.N0 S)), SupportCollar S (W : Set _) →
      ∀ U : SupportedConfig S W N, SupportedCriticalField S hG W U → (∀ b, U b ∈ G.carrier) →
      ∀ α : ℝ, 0 ≤ α → α ≤ δ → SupportedChartPlaquettes S W U α →
      ∀ (j : ℕ) (I : Set (Site (SequenceAverages.N0 S))), HasLayerCollar S W j I →
      ∀ ε : ℝ, 0 ≤ ε → PlaqBoundHS (supportedConfigValue S W U)
        (collarSites S j I 10) (ε * (a0 S / sp S.L S.k j) ^ 2) →
      ∀ K : Form1 N (SequenceAverages.N0 S), (∀ i x, K i x ∈ G.lie) →
      (∀ c ∈ retainedLayerBonds S (S.ef '' W),
        (∃ x ∈ I, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2) →
          Qseq S (fun _ ↦ True) logM (supportedConfigValue S W U) K c = 0) →
      ∀ κ : ℝ, 0 ≤ κ → (∀ x ∈ collarSites S j I 10, ∀ μ ν,
        IsPlaquetteFormBound (supportedConfigValue S W U) K (a0 S) (sp S.L S.k j) κ μ ν x) →
      ‖fderiv ℂ (fun X ↦ plaquetteActionOn W (meetWeight I)
        (expMul (aC S) X (supportedConfigValue S W U))) 0 K‖ ≤
          C * ε * κ * (#(collarSites S j I 10) * (a0 S / sp S.L S.k j) ^ 4) := by
  classical
  obtain ⟨δ, hδ, C, hC, hcut⟩ :=
    exists_norm_fderiv_plaquetteActionOn_le_of_critical_of_cut (G := G) hG hL
  refine ⟨δ, hδ, 5 * C, by positivity, ?_⟩
  intro S hSL hRM W hW U hcrit hU α hα hαδ hP j I hI ε hε hPε K hK hQ κ hκ hKκ
  have hRM' : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have ha := a0_pos S
  have hs : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos _
  have has : a0 S ≤ sp S.L S.k j := WalkFamilies.a0_le_sp j
  have hnear : ∀ {r r' t : ℝ} {x y : Site (SequenceAverages.N0 S)}, x ∈ nearSites S j I r →
      dist (S.ef x) (S.ef y) ≤ t * sp S.L S.k j → r + t ≤ r' → y ∈ nearSites S j I r' := by
    intro r r' t x y hx hxy hr
    obtain ⟨x₀, hx₀, hd⟩ := mem_nearSites.1 hx
    refine mem_nearSites.2 ⟨x₀, hx₀, (dist_triangle _ (S.ef x) _).trans ?_⟩
    nlinarith
  have hunit : ∀ {r r' : ℝ} {x : Site (SequenceAverages.N0 S)} (i : Fin 4),
      x ∈ nearSites S j I r → r + 1 ≤ r' → x + unit _ i ∈ nearSites S j I r' := fun i hx hr ↦
    hnear hx ((WalkFamilies.dist_ef_add_unit' _ i).trans (has.trans_eq (one_mul _).symm)) hr
  have hunit' : ∀ {r r' : ℝ} {x : Site (SequenceAverages.N0 S)} (i : Fin 4),
      x + unit _ i ∈ nearSites S j I r → r + 1 ≤ r' → x ∈ nearSites S j I r' := fun i hx hr ↦
    hnear hx ((dist_comm _ _).trans_le ((WalkFamilies.dist_ef_add_unit' _ i).trans
      (has.trans_eq (one_mul _).symm))) hr
  have hself : ∀ x ∈ I, x ∈ nearSites S j I 0 := fun x hx ↦
    mem_nearSites.2 ⟨x, hx, by simp⟩
  have hmono : ∀ {r r' : ℝ} {x : Site (SequenceAverages.N0 S)}, x ∈ nearSites S j I r → r ≤ r' →
      x ∈ nearSites S j I r' := fun hx hr ↦ hnear (t := 0) hx (by simp) (by linarith)
  have hzero : 0 ≤ 5 * C * ε * κ * (#(collarSites S j I 10) * (a0 S / sp S.L S.k j) ^ 4) := by
    positivity
  obtain rfl | hne := I.eq_empty_or_nonempty
  · have h0 : (meetWeight (∅ : Set (Site (SequenceAverages.N0 S)))) = 0 := by
      funext p
      exact not_not.1 fun h ↦ meetWeight_ne_zero_iff.1 h (by simp [PlaqIn])
    have h1 : (fun X ↦ plaquetteActionOn W (meetWeight (∅ : Set (Site (SequenceAverages.N0 S))))
        (expMul (aC S) X (supportedConfigValue S W U))) = fun _ ↦ 0 := by
      funext X
      simp [h0, plaquetteActionOn]
    rw [h1]
    simpa using hzero
  -- the sites of the blocks of a bond near the region
  have hblock : ∀ (c : LBond S) {x y : Site (SequenceAverages.N0 S)}, c.1.1 ≤ j →
      S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 → S.ef y ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 →
        dist (S.ef x) (S.ef y) ≤ 3 * sp S.L S.k j := fun c x y hc hx hy ↦ by
    have h1 := (dist_ends_le c hx).1
    have h2 := (dist_ends_le c hy).1
    have h3 : c.ac ≤ sp S.L S.k j := S.sp_mono hc
    rw [dist_comm] at h2
    linarith [dist_triangle (S.ef x) c.1.2.1 (S.ef y)]
  let s : Finset (LBond S) := {c | c ∈ retainedLayerBonds S (S.ef '' W) ∧
    (∃ x ∈ nearSites S j I 6, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2) ∧
      ∀ x ∈ I, S.ef x ∉ S.blocks c.1.1 c.1.2.1 c.1.2.2}
  have hs' : ∀ c ∈ s, c ∈ retainedLayerBonds S (S.ef '' W) ∧ c.1.1 = j ∧
      (∀ y, S.ef y ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2 → y ∈ nearSites S j I 9) ∧
        ∀ x ∈ I, S.ef x ∉ S.blocks c.1.1 c.1.2.1 c.1.2.2 := fun c hc ↦ by
    obtain ⟨-, h1, ⟨x, hx, hxc⟩, h2⟩ := mem_filter.1 hc
    have h3 := hI.scale_eq hRM' c (hmono hx (by norm_num)) hxc h2
    exact ⟨h1, h3, fun y hy ↦ hnear hx (hblock c h3.le hxc hy) (by norm_num), h2⟩
  have hW10 : ∀ y ∈ nearSites S j I 10, y ∈ W := fun y hy ↦
    (hI.mem_and_sc_le_of_mem_nearSites (by norm_num) hy).1
  have hθ0 : ∀ {y}, regionCutoff S j I y ≠ 0 → y ∈ nearSites S j I 6 :=
    mem_nearSites_of_regionCutoff_ne_zero hne
  have key := hcut S hSL W hW U hcrit hU K hK j hI.one_le (regionCutoff S j I)
    (regionCutoff_mem_Icc j I) (abs_regionCutoff_add_unit_sub_le j I)
    (fun y hy i ↦ ⟨hW10 _ (hmono (hθ0 hy) (by norm_num)),
      hW10 _ (hunit i (hθ0 hy) (by norm_num))⟩) s
    (fun c hc hcs ↦ ?_) (fun c hc ↦ ?_) (fun c hc ↦ ?_) ε hε (fun c hc ↦ ?_) κ hκ
    (fun c hc i x hx ↦ ?_) (meetWeight I) (fun p _ ↦ ⟨meetWeight_mem_Icc I p, fun hp ↦ ?_⟩)
    (collarSites S j I 10) (fun p hp hp1 hpθ ↦ ?_)
  · -- the sum of the two terms
    have h1 : (#s : ℝ) ≤ 4 * (#(collarSites S j I 10) * (a0 S / sp S.L S.k j) ^ 4) := by
      have h2 := hI.card_mul_le hRM' (s := s) fun c hc ↦ (mem_filter.1 hc).2.2
      have h3 : #(collarSites S j I 8) ≤ #(collarSites S j I 10) := card_le_card fun x hx ↦
        mem_collarSites.2 ((mem_collarSites.1 hx).imp_left (hmono · (by norm_num)))
      have h4 : a0 S / sp S.L S.k j = ((S.L : ℝ) ^ j)⁻¹ := by
        have : a0 S ≠ 0 := ha.ne'
        have hL0 : (S.L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.Lpos.ne'
        rw [show sp S.L S.k j = (S.L : ℝ) ^ j * a0 S from rfl]
        field_simp
      rw [h4, inv_pow, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀
        (pow_pos (pow_pos (Nat.cast_pos.2 S.Lpos) _) _)]
      have h5 : (#s * (S.L ^ j) ^ 4 : ℝ) ≤ #(collarSites S j I 8) * 4 := by exact_mod_cast h2
      have h6 : (#(collarSites S j I 8) : ℝ) ≤ #(collarSites S j I 10) := by exact_mod_cast h3
      linarith
    refine key.trans ?_
    calc _ ≤ C * ε * κ * (4 * (#(collarSites S j I 10) * (a0 S / sp S.L S.k j) ^ 4) +
          #(collarSites S j I 10) * (a0 S / sp S.L S.k j) ^ 4) := by gcongr
      _ = _ := by ring
  · -- the other bonds of the layers
    by_cases h1 : ∃ x ∈ I, S.ef x ∈ S.blocks c.1.1 c.1.2.1 c.1.2.2
    · obtain ⟨x, hx, hxc⟩ := h1
      have h2 := hI.scale_le hRM' c (hmono (hself x hx) (by norm_num)) hxc
      exact Or.inr ⟨fun i y hy ↦ regionCutoff_eq_one
        (hnear (hself x hx) (hblock c h2 hxc hy.1) (by norm_num)), hQ c hc ⟨x, hx, hxc⟩⟩
    · refine Or.inl fun i y hy ↦ not_not.1 fun h2 ↦ hcs (mem_filter.2 ⟨mem_univ _, hc,
        ⟨y, hθ0 h2, hy.1⟩, fun x hx hxc ↦ h1 ⟨x, hx, hxc⟩⟩)
  · obtain ⟨h1, h2, h3, -⟩ := hs' c hc
    refine ⟨h1, h2, fun y hy ↦ hW10 y (hmono (h3 y hy) (by norm_num)), fun c' hc' hlt hin ↦ ?_⟩
    obtain ⟨-, -, ⟨x, hx, hxc⟩, -⟩ := mem_filter.1 hc
    have h4 := (dist_ends_le c hxc).1
    rw [LBond.ac, h2] at h4
    have h5 := hI.scale_le hRM' c' (x := initialFine S c) (hnear (t := 3 / 2) hx
      (by rwa [ef_initialFine]) (by norm_num)) (by rw [ef_initialFine]; exact hin.1)
    omega
  · -- the regularity on the row boxes
    obtain ⟨h1, h2, h3, -⟩ := hs' c hc
    have hbox : ∀ y ∈ rowBox S c, y ∈ (W : Set _) ∩ S.toDomSeq.Ω (c.1.1 - 1) := fun y hy ↦ by
      refine ⟨?_, S.mem_toDomSeq_Ω.2 (rowBox_mem_prev S hRM c hy)⟩
      obtain ⟨-, -, ⟨x, hx, hxc⟩, -⟩ := mem_filter.1 hc
      have h4 := rowBox_dist S c hy
      have h5 := dist_ends_le c hxc
      have h6 : dist (S.ef x) (center S c) ≤ 3 / 2 * c.ac := by
        unfold center
        split_ifs
        exacts [h5.1, h5.2]
      rw [LBond.ac, h2] at h4 h6
      rw [dist_comm] at h4
      refine hW10 _ (hnear (t := 7 / 2) hx ?_ (by norm_num))
      linarith [dist_triangle (S.ef x) (center S c) (S.ef y)]
    intro i k x hx
    exact (hP.plaqBoundHS hα ((Nat.sub_le _ _).trans c.2.1) i k x
      ⟨hbox _ hx.1, hbox _ hx.2.1, hbox _ hx.2.2.1, hbox _ hx.2.2.2⟩).trans
        (mul_le_mul_of_nonneg_right hαδ (sq_nonneg _))
  · obtain ⟨h1, h2, h3, h4⟩ := hs' c hc
    have h5 : ∀ y ∈ S.ef ⁻¹' S.blocks c.1.1 c.1.2.1 c.1.2.2,
        y ∈ (collarSites S j I 10 : Set _) := fun y hy ↦ mem_coe.2 (mem_collarSites.2
      ⟨hmono (h3 y hy) (by norm_num), fun h ↦ h4 y h hy⟩)
    intro i k x hx
    rw [LBond.ac, h2]
    exact hPε i k x ⟨h5 _ hx.1, h5 _ hx.2.1, h5 _ hx.2.2.1, h5 _ hx.2.2.2⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hs' c hc
    rw [LBond.ac, h2]
    exact (hKκ x (mem_collarSites.2 ⟨hmono (h3 x hx.1) (by norm_num), fun h ↦ h4 x h hx.1⟩) i i).fst
  · -- a plaquette which meets the region
    have h1 := meetWeight_ne_zero_iff.1 hp
    obtain ⟨y, hy, hyp⟩ : ∃ y ∈ I, y = p.1 ∨ y = p.1 + unit _ p.2.1 ∨ y = p.1 + unit _ p.2.2 ∨
        y = p.1 + unit _ p.2.1 + unit _ p.2.2 := by
      by_contra h
      push Not at h
      exact h1 ⟨fun h2 ↦ (h _ h2).1 rfl, fun h2 ↦ (h _ h2).2.1 rfl, fun h2 ↦ (h _ h2).2.2.1 rfl,
        fun h2 ↦ (h _ h2).2.2.2 rfl⟩
    have hp0 : p.1 ∈ nearSites S j I 2 := by
      obtain rfl | rfl | rfl | rfl := hyp
      · exact hmono (hself _ hy) (by norm_num)
      · exact hunit' _ (hself _ hy) (by norm_num)
      · exact hunit' _ (hself _ hy) (by norm_num)
      · exact hunit' (r := 1) _ (hunit' _ (hself _ hy) (by norm_num)) (by norm_num)
    exact ⟨regionCutoff_eq_one (hmono hp0 (by norm_num)),
      regionCutoff_eq_one (hunit _ hp0 (by norm_num)),
      regionCutoff_eq_one (hunit _ hp0 (by norm_num))⟩
  · -- the plaquettes with no corner in the region
    have hp0 : p.1 ∈ nearSites S j I 7 := by
      obtain h | h | h := hpθ
      · exact hmono (hθ0 h) (by norm_num)
      · exact hunit' _ (hθ0 h) (by norm_num)
      · exact hunit' _ (hθ0 h) (by norm_num)
    have h1 := meetWeight_ne_one_iff.1 hp1
    have h2 : ∀ {y}, y ∈ nearSites S j I 9 → y ∉ I → y ∈ collarSites S j I 10 := fun hy hyI ↦
      mem_collarSites.2 ⟨hmono hy (by norm_num), hyI⟩
    have hp2 := h2 (hmono hp0 (by norm_num)) h1.1
    exact ⟨hp2, hKκ _ hp2 _ _, hPε _ _ _ ⟨mem_coe.2 hp2,
      mem_coe.2 (h2 (hunit _ hp0 (by norm_num)) h1.2.1),
      mem_coe.2 (h2 (hunit _ hp0 (by norm_num)) h1.2.2.1),
      mem_coe.2 (h2 (hunit (r := 8) _ (hunit _ hp0 (by norm_num)) (by norm_num)) h1.2.2.2)⟩⟩

end CoreLean.RetainedVariational
