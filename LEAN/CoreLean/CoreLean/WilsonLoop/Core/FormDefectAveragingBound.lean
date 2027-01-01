module

public import CoreLean.WilsonLoop.Core.FormDefectAveraging
import CoreLean.ParamFieldN
import CoreLean.WilsonLoop.Core.BlockTransportUnitary
import CoreLean.WilsonLoop.Core.BondAverageBounds

/-!
# The averaging source on the exceptional layers

## Main statements

* `SequenceOperators.card_layerAveragesThrough_scale_mem_le` counts at most eight rows
  per order through a fine bond.
* `SequenceOperators.norm_QseqStar_apply_le_of_scale_le_one` bounds the transpose at one
  bond when only orders zero and one contribute there.
* `Lattices.SeqDom.IsLocalShift.norm_averagingSource_le_of_short_rows` bounds the source
  from kernel bounds at order one, including the case `R M = L`.
* `Lattices.SeqDom.IsLocalShift.exists_norm_averagingSource_le_of_short_margin` bounds the
  averaging source on the extra shell and the first shared shell, for `L ≤ R M`.

## Implementation notes

Only orders zero and one contribute to `averagingSource`, since all higher orders are shared.
At order zero the average is the identity. At order one the blocks of the row lie near the first
domain of run B. In the margin estimate the field is small there and Core `lem:average-kernels`
bounds the average. A row reading a fine bond has one endpoint at the centre of the block
containing the initial site of that bond. This gives at most two rows per direction and order,
hence at most 16 contributing rows without a separation argument. We apply the duality of
Supplement `lem:average-square` to the whole average.

## References

Supplement `def:two-local-sequences`, `lem:average-square`, `prop:form-defect`,
Core `lem:average-kernels`.
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages SFBounds
  WalkLocal Blocks SmallFieldBlocks BlockFormDirichlet.LayerBump

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

namespace SequenceOperators

variable {S : SeqDom}

/-- Two sites of the two blocks of order `j` of a bond have distance less than `2 L ^ j`
(the reading boxes in the proof of Supplement `lem:average-square`). -/
theorem dinf_lt_of_mem_Xc {j : ℕ} {y x z : Site (SequenceAverages.N0 S)} {μ : Fin 4}
    (hx : x ∈ Xc S j y μ) (hz : z ∈ Xc S j y μ) : dinf z x < 2 * S.L ^ j := by
  have hend {w} (hw : w ∈ Xc S j y μ) :
      ∃ c, (c = y ∨ c = ynext S j y μ) ∧ dinf w c ≤ half S.L j := by
    rcases mem_union.1 hw with h | h
    · exact ⟨_, .inl rfl, Finset.sup_le fun ν _ ↦ cd_le_of_mem (S := S.toDomSeq) h ν⟩
    · exact ⟨_, .inr rfl, Finset.sup_le fun ν _ ↦ cd_le_of_mem (S := S.toDomSeq) h ν⟩
  have hstep : dinf (ynext S j y μ) y ≤ S.L ^ j := (dinf_le_d1 _ _).trans (d1_ynext_le j y μ)
  obtain ⟨c, hc, hzc⟩ := hend hz
  obtain ⟨d, hd, hxd⟩ := hend hx
  have hcd : dinf c d ≤ S.L ^ j := by
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
    · simp [dinf_self]
    · rwa [dinf_comm]
    · exact hstep
    · simp [dinf_self]
  have h₁ := dinf_triangle z c x
  have h₂ := dinf_triangle c d x
  rw [dinf_comm d x] at h₂
  have := two_half_add_one S.L_odd j
  omega

/-- At order zero the average reads the value at a bond of its support (Core
`def:relative-average-order`). -/
theorem exists_mem_support_Qseq_eq [NeZero N] (U : Config N (SequenceAverages.N0 S))
    (c : LBond S) (hc : c.scale = 0) : ∃ b ∈ layerAverageSupport S c,
      ∀ A : Form1 N (SequenceAverages.N0 S), Qseq S (fun _ ↦ True) logM U A c = A b.2 b.1 := by
  classical
  refine ⟨(initialFine S c, c.1.2.2), ?_, fun A ↦ Qseq_scale_zero _ _ _ _ _ _ hc⟩
  have hself (w : Site (SequenceAverages.N0 S)) : w ∈ Blk S.toDomSeq 0 w :=
    mem_filter.2 ⟨mem_univ _, cen_zero S w⟩
  rw [layerAverageSupport, hc]
  refine mem_filter.2 ⟨mem_univ _, mem_union_left _ (hself _), mem_union_right _ ?_⟩
  rw [show ynext S 0 (initialFine S c) c.1.2.2 = initialFine S c + unit _ c.1.2.2 by
    simp [ynext]]
  exact hself _

/-- At most eight rows per order in `J` read a given fine bond. This counts the support
boxes in the duality argument of Supplement `lem:average-square` for arbitrary orders,
without any separation condition on the layers. -/
theorem card_layerAveragesThrough_scale_mem_le (x : Site (SequenceAverages.N0 S)) (i : Fin 4)
    (J : Finset ℕ) :
    ((layerAveragesThrough S x i).filter (fun c ↦ c.scale ∈ J)).card ≤ 8 * J.card := by
  classical
  have hinj : Function.Injective (rowIndex S) := by
    intro c d h
    apply Subtype.ext
    have he := congrArg (fun q : ℕ × Site (SequenceAverages.N0 S) × Fin 4 ↦
      (q.1, S.ef q.2.1, q.2.2)) h
    simpa only [rowIndex, ef_initialFine, LBond.scale] using he
  -- The Boolean records which endpoint is the centre of the block containing x.
  let row (q : ℕ × Fin 4 × Bool) :=
    let z := cen S.L q.1 x
    (q.1, if q.2.2 then z - ((S.L ^ q.1 : ℕ) : ZMod (SequenceAverages.N0 S)) •
      unit _ q.2.1 else z, q.2.1)
  rw [← card_image_of_injective _ hinj]
  refine (card_le_card (t := (J ×ˢ univ).image row) ?_).trans
    (card_image_le.trans (by simp [Nat.mul_comm]))
  intro q hq
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hq
  obtain ⟨hb, hj⟩ := mem_filter.1 hc
  have hs : (x, i) ∈ layerAverageSupport S c := (mem_filter.1 hb).2
  have hx : x ∈ Xc S c.scale (initialFine S c) c.1.2.2 := (mem_filter.1 hs).2.1
  rcases mem_union.1 hx with h | h
  · have he : cen S.L c.scale x = initialFine S c := (mem_filter.1 h).2
    refine mem_image.2 ⟨(c.scale, c.1.2.2, false), mem_product.2 ⟨hj, mem_univ _⟩, ?_⟩
    simp [row, he, rowIndex]
  · have he : cen S.L c.scale x = ynext S c.scale (initialFine S c) c.1.2.2 :=
      (mem_filter.1 h).2
    refine mem_image.2 ⟨(c.scale, c.1.2.2, true), mem_product.2 ⟨hj, mem_univ _⟩, ?_⟩
    simp [row, he, rowIndex, ynext]

variable [NeZero N]

/-- Duality at a bond given the sum of the norms of the data there
(Supplement `lem:average-square`). -/
private theorem norm_QseqStar_apply_le_of_sum
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {U : Config N (SequenceAverages.N0 S)} {μ : LBond S → Mat} {i : Fin 4}
    {x : Site (SequenceAverages.N0 S)} {K m : ℝ} (hK : 0 ≤ K)
    (hrow : ∀ c, (x, i) ∈ layerAverageSupport S c → μ c ≠ 0 →
      ∀ A : Form1 N (SequenceAverages.N0 S), ‖Qseq S (fun _ ↦ True) logM U A c‖ ≤
        K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖)
    (hsum : ∑ c ∈ layerAveragesThrough S x i, ‖μ c‖ ≤ 16 * m) :
    ‖QseqStar S (fun _ ↦ True) logM U μ i x‖ ≤ 16 * N * K * m := by
  classical
  have h := WalkFamilies.qseqStar_site_le_loc hn U hK μ i x fun c hc h0 A ↦ by
    rw [← qseq_rowIndex]
    exact hrow c hc h0 A
  refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hK)
    (Nat.cast_nonneg N)).trans_eq (by ring : (N : ℝ) * (K * (16 * m)) = _))
  convert hsum using 2
  unfold layerAveragesThrough layerAverageSupport
  congr

/-- The bound of the transpose of the averages (Core `prop:parameter-field`(viii)) at one
bond. The kernel bound of Core `lem:average-kernels` is needed only on the rows which read the
bond and where `μ` is not zero. -/
theorem norm_QseqStar_apply_le_of_rows
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {U : Config N (SequenceAverages.N0 S)} {μ : LBond S → Mat} {i : Fin 4}
    {x : Site (SequenceAverages.N0 S)} {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hrow : ∀ c, (x, i) ∈ layerAverageSupport S c → μ c ≠ 0 →
      ∀ A : Form1 N (SequenceAverages.N0 S), ‖Qseq S (fun _ ↦ True) logM U A c‖ ≤
        K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖)
    (hμ : ∀ c, (x, i) ∈ layerAverageSupport S c → ‖μ c‖ ≤ m) :
    ‖QseqStar S (fun _ ↦ True) logM U μ i x‖ ≤ 16 * N * K * m := by
  exact norm_QseqStar_apply_le_of_sum hn hK hrow
    (sum_layerAveragesThrough_norm_le hR hm fun c hc ↦ hμ c (mem_filter.1 hc).2)

/-- The transpose estimate of Supplement `lem:average-square` for the two exceptional
orders in `prop:form-defect`. Only nonzero data on rows through the given bond need the
order restriction and the kernel bound (assumed here, expected from Core
`lem:average-kernels`). -/
theorem norm_QseqStar_apply_le_of_scale_le_one
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {U : Config N (SequenceAverages.N0 S)} {μ : LBond S → Mat} {i : Fin 4}
    {x : Site (SequenceAverages.N0 S)} {K m : ℝ} (hK : 0 ≤ K) (hm : 0 ≤ m)
    (hsc : ∀ c, (x, i) ∈ layerAverageSupport S c → μ c ≠ 0 → c.scale ≤ 1)
    (hrow : ∀ c, (x, i) ∈ layerAverageSupport S c → μ c ≠ 0 →
      ∀ A : Form1 N (SequenceAverages.N0 S), ‖Qseq S (fun _ ↦ True) logM U A c‖ ≤
        K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖)
    (hμ : ∀ c, (x, i) ∈ layerAverageSupport S c → ‖μ c‖ ≤ m) :
    ‖QseqStar S (fun _ ↦ True) logM U μ i x‖ ≤ 16 * N * K * m := by
  classical
  apply norm_QseqStar_apply_le_of_sum hn hK hrow
  let rows := (layerAveragesThrough S x i).filter (fun c ↦ c.scale ∈ range 2)
  have hcard : rows.card ≤ 16 := by
    simpa only [card_range] using card_layerAveragesThrough_scale_mem_le x i (range 2)
  have hzero (c) (hc : c ∈ layerAveragesThrough S x i) (hout : c ∉ rows) : ‖μ c‖ = 0 := by
    apply norm_eq_zero.mpr
    by_contra hne
    have hle := hsc c (mem_filter.1 hc).2 hne
    exact hout (mem_filter.2 ⟨hc, mem_range.2 (Nat.lt_succ_of_le hle)⟩)
  rw [← sum_subset (filter_subset _ _) hzero]
  have hbound (c) (hc : c ∈ rows) : ‖μ c‖ ≤ m :=
    hμ c (mem_filter.1 (mem_filter.1 hc).1).2
  refine (sum_le_card_nsmul rows _ m hbound).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le_ofNat.2 hcard) hm

omit [NeZero N] in
/-- An average bounded by the mean over its support is at most `8 K M` (Core
`lem:average-kernels`). -/
theorem norm_le_of_sum_support (c : LBond S) {A : Form1 N (SequenceAverages.N0 S)}
    {a K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (h : a ≤ K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖)
    (hA : ∀ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖ ≤ M) : a ≤ 8 * K * M := by
  have hcard : ((layerAverageSupport S c).card : ℝ) ≤ 8 * ((S.L : ℝ) ^ c.scale) ^ 4 := by
    exact_mod_cast card_Bq S c.2.1 (initialFine_inLat S c) c.1.2.2
  have hL : 0 < ((S.L : ℝ) ^ c.scale) ^ 4 := by have := S.Lpos; positivity
  have hsum := sum_le_card_nsmul _ _ M hA
  rw [nsmul_eq_mul] at hsum
  calc a ≤ K * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * (8 * ((S.L : ℝ) ^ c.scale) ^ 4 * M) :=
        h.trans (by gcongr; exact hsum.trans (by gcongr))
    _ = 8 * K * M := by
        rw [mul_assoc K, ← mul_assoc _ (8 * _), mul_comm (8 : ℝ), inv_mul_cancel_left₀ hL.ne']
        ring

end SequenceOperators

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift)

/-- The rows of run B which are not shared with run A have order zero or one (Supplement
`prop:form-defect`). -/
theorem scale_le_one_of_not_shared (c : LBond s.fine)
    (h : ¬(c.1.1 ≠ 0 ∧ s.sharedRow (c.1.1 - 1) c.1.2.1 c.1.2.2)) : c.scale ≤ 1 := by
  by_contra! hc
  change 1 < c.1.1 at hc
  exact h ⟨by omega, fun h0 ↦ by omega⟩

/-- A site within two spacings of the initial end of a row of order one lies within three
spacings of the first domain of run B (Supplement `def:two-local-sequences`). -/
theorem exists_mem_E_dist_le (c : LBond s.fine) (hc : c.scale = 1)
    {z : Site (SequenceAverages.N0 s.fine)}
    (hz : dist (s.fine.ef z) (s.fine.ef (initialFine s.fine c)) ≤ 2 * sp S.L s.fine.k c.scale) :
    ∃ t ∈ s.E, dist (s.fine.ef z) t ≤ 3 * sp S.L s.fine.k 1 := by
  have hΩ : s.fine.Ω c.1.1 = s.E := by rw [show c.1.1 = 1 from hc, fine_Ω_one]
  have hb := s.fine.dist_bend c.1.1 c.1.2.1 c.1.2.2
  have hpos : 0 < sp S.L s.fine.k 1 := Lattices.sp_pos S.Lpos 1
  rw [ef_initialFine, hc] at hz
  change dist _ _ ≤ sp S.L s.fine.k c.scale at hb
  rw [hc] at hb
  rcases c.2.2.2.1 with h | h
  · exact ⟨_, hΩ ▸ h, by linarith⟩
  · rw [← bend_eq_step] at h
    exact ⟨_, hΩ ▸ h, (dist_triangle _ _ _).trans ((add_le_add hz hb).trans_eq (by ring))⟩

/-- At the rows of order at most one which read a bond of `Δ(y)`, the average is at most
`L ^ 4 (a_c / ℓ) ^ 2 M`, with `ℓ` the spacing at `y` and `M` a bound near `y` (Supplement
`prop:form-defect`). The kernel bound of Core `lem:average-kernels` is assumed here at the rows
of order one. -/
theorem sq_mul_norm_Qseq_le [NeZero N] {U : Config N (SequenceAverages.N0 s.fine)}
    (hrow : ∀ c : LBond s.fine, c.scale = 1 → ∀ B : Form1 N (SequenceAverages.N0 s.fine),
      ‖Qseq s.fine (fun _ ↦ True) logM U B c‖ ≤ 2 * (((s.fine.L : ℝ) ^ c.scale) ^ 4)⁻¹ *
        ∑ b ∈ layerAverageSupport s.fine c, ‖B b.2 b.1‖)
    (hR : S.L ≤ S.R * S.L ^ S.mM) {A : Form1 N (SequenceAverages.N0 s.fine)}
    {x y : Site (SequenceAverages.N0 s.fine)} (hy : y ∈ detB s.fine.toDomSeq)
    (hy₁ : s.fine.toDomSeq.sc y ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ μ z, z ∈ shellSites s.fine y → ‖A μ z‖ ≤ M)
    (hx : x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y) {μ : Fin 4} (c : LBond s.fine)
    (hc : c.scale ≤ 1) (hxc : (x, μ) ∈ layerAverageSupport s.fine c) :
    sp S.L s.fine.k (s.fine.toDomSeq.sc y) ^ 2 * ‖Qseq s.fine (fun _ ↦ True) logM U A c‖ ≤
      (S.L : ℝ) ^ 4 * c.ac ^ 2 * M := by
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hpos (i : ℕ) : 0 < sp S.L s.fine.k i := Lattices.sp_pos S.Lpos i
  have hl := (hpos (s.fine.toDomSeq.sc y)).le
  have hl₁ : sp S.L s.fine.k (s.fine.toDomSeq.sc y) ≤ sp S.L s.fine.k 1 := s.fine.sp_mono hy₁
  have hsupp (b) (hb : b ∈ layerAverageSupport s.fine c) : ‖A b.2 b.1‖ ≤ M := by
    have hd := dinf_lt_of_mem_Xc (mem_filter.1 hxc).2.1 (mem_filter.1 hb).2.1
    have hp := Nat.pow_le_pow_right s.fine.Lpos hc
    rw [pow_one] at hp
    have hlt : dinf b.1 x < 2 * s.fine.L := hd.trans_le (Nat.mul_le_mul_left 2 hp)
    exact hA _ _ (mem_shellSites_of_dinf s.fine hR hy hx hlt.le (.inl hlt))
  have hac : c.ac = sp S.L s.fine.k c.scale := rfl
  obtain h0 | h1 : c.scale = 0 ∨ c.scale = 1 := by omega
  · obtain ⟨b, hb, hbA⟩ := exists_mem_support_Qseq_eq U c h0
    rw [hbA, hac, h0]
    refine mul_le_mul ?_ (hsupp b hb) (norm_nonneg _) (by positivity)
    calc sp S.L s.fine.k (s.fine.toDomSeq.sc y) ^ 2 ≤ (S.L * sp S.L s.fine.k 0) ^ 2 := by
          rw [← SeqDom.sp_succ]; gcongr
      _ = (S.L : ℝ) ^ 2 * sp S.L s.fine.k 0 ^ 2 := mul_pow _ _ _
      _ ≤ _ := by gcongr <;> linarith
  · have hQA := norm_le_of_sum_support c zero_le_two hM (hrow c h1 A) hsupp
    have h16 : (16 : ℝ) ≤ (S.L : ℝ) ^ 4 :=
      (by norm_num : (16 : ℝ) ≤ 3 ^ 4).trans (by gcongr)
    rw [hac, h1]
    calc sp S.L s.fine.k (s.fine.toDomSeq.sc y) ^ 2 * _
        ≤ sp S.L s.fine.k 1 ^ 2 * (8 * 2 * M) := by gcongr
      _ = 16 * (sp S.L s.fine.k 1 ^ 2 * M) := by ring
      _ ≤ (S.L : ℝ) ^ 4 * (sp S.L s.fine.k 1 ^ 2 * M) := by gcongr
      _ = _ := by ring

/-- The averaging source on the extra shell and the first shared shell of Supplement
`prop:form-defect`, down to the separation product `R M = L`. The kernel bound at order
one is assumed here (expected from Core `lem:average-kernels`). -/
theorem norm_averagingSource_le_of_short_rows [NeZero N]
    {U : Config N (SequenceAverages.N0 s.fine)}
    (hrow : ∀ c : LBond s.fine, c.scale = 1 → ∀ B : Form1 N (SequenceAverages.N0 s.fine),
      ‖Qseq s.fine (fun _ ↦ True) logM U B c‖ ≤ 2 * (((s.fine.L : ℝ) ^ c.scale) ^ 4)⁻¹ *
        ∑ b ∈ layerAverageSupport s.fine c, ‖B b.2 b.1‖)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT (S.k + 1) l) (hR : S.L ≤ S.R * S.L ^ S.mM)
    {aa : ℝ} (haa : 0 ≤ aa) {A : Form1 N (SequenceAverages.N0 s.fine)}
    {x y : Site (SequenceAverages.N0 s.fine)} (hy : y ∈ detB s.fine.toDomSeq)
    (hy₁ : s.fine.toDomSeq.sc y ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ μ z, z ∈ shellSites s.fine y → ‖A μ z‖ ≤ M)
    (hx : x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y) (μ : Fin 4) :
    sp S.L s.fine.k (s.fine.toDomSeq.sc y) * ‖s.averagingSource U aa A μ x‖ ≤
      32 * N * (S.L : ℝ) ^ 4 * aa * ((sp S.L s.fine.k (s.fine.toDomSeq.sc y))⁻¹ * M) := by
  classical
  have hq := s.sq_mul_norm_Qseq_le hrow hR hy hy₁ hM hA hx (μ := μ)
  have hl : 0 < sp S.L s.fine.k (s.fine.toDomSeq.sc y) := Lattices.sp_pos S.Lpos _
  generalize sp S.L s.fine.k (s.fine.toDomSeq.sc y) = l at hq hl ⊢
  have hb : ‖s.averagingSource U aa A μ x‖ ≤
      16 * N * 2 * ((S.L : ℝ) ^ 4 * aa * ((l ^ 2)⁻¹ * M)) := by
    refine norm_QseqStar_apply_le_of_scale_le_one (S := s.fine) hn zero_le_two (by positivity)
      (fun c _ h0 ↦ s.scale_le_one_of_not_shared c fun h ↦ h0 (ite_eq_left h))
      (fun c _ h0 B ↦ ?_) fun c hxc ↦ ?_
    · have hc := s.scale_le_one_of_not_shared c fun h ↦ h0 (ite_eq_left h)
      obtain h0 | h1 : c.scale = 0 ∨ c.scale = 1 := by omega
      · obtain ⟨b, hb, hbB⟩ := exists_mem_support_Qseq_eq U c h0
        have h := single_le_sum (f := fun b ↦ ‖B b.2 b.1‖) (fun _ _ ↦ norm_nonneg _) hb
        rw [hbB, h0]
        norm_num only [pow_zero, one_pow, inv_one, mul_one]
        exact h.trans (le_mul_of_one_le_left (sum_nonneg fun _ _ ↦ norm_nonneg _) one_le_two)
      · exact hrow c h1 B
    · split_ifs with h
      · rw [norm_zero]
        positivity
      have hac := c.ac_pos
      rw [norm_neg, norm_smul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg haa, Real.norm_of_nonneg hac.le]
      calc aa * (c.ac ^ 2)⁻¹ * _ = aa * (l ^ 2)⁻¹ * (c.ac ^ 2)⁻¹ * (l ^ 2 * _) := by field_simp
        _ ≤ aa * (l ^ 2)⁻¹ * (c.ac ^ 2)⁻¹ * ((S.L : ℝ) ^ 4 * c.ac ^ 2 * M) :=
          mul_le_mul_of_nonneg_left (hq c (s.scale_le_one_of_not_shared c h) hxc) (by positivity)
        _ = _ := by field_simp
  refine (mul_le_mul_of_nonneg_left hb hl.le).trans_eq ?_
  field_simp
  ring

/-- The duality step for the averaging source of Supplement `prop:form-defect`. The kernel bound
of Core `lem:average-kernels` is assumed here at the rows of order one. -/
theorem norm_averagingSource_le_of_rows [NeZero N] {U : Config N (SequenceAverages.N0 s.fine)}
    (hrow : ∀ c : LBond s.fine, c.scale = 1 → ∀ B : Form1 N (SequenceAverages.N0 s.fine),
      ‖Qseq s.fine (fun _ ↦ True) logM U B c‖ ≤ 2 * (((s.fine.L : ℝ) ^ c.scale) ^ 4)⁻¹ *
        ∑ b ∈ layerAverageSupport s.fine c, ‖B b.2 b.1‖)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT (S.k + 1) l) (hR : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {aa : ℝ} (haa : 0 ≤ aa) {A : Form1 N (SequenceAverages.N0 s.fine)}
    {x y : Site (SequenceAverages.N0 s.fine)} (hy : y ∈ detB s.fine.toDomSeq)
    (hy₁ : s.fine.toDomSeq.sc y ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    (hA : ∀ μ z, z ∈ shellSites s.fine y → ‖A μ z‖ ≤ M)
    (hx : x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y) (μ : Fin 4) :
    sp S.L s.fine.k (s.fine.toDomSeq.sc y) * ‖s.averagingSource U aa A μ x‖ ≤
      32 * N * (S.L : ℝ) ^ 4 * aa * ((sp S.L s.fine.k (s.fine.toDomSeq.sc y))⁻¹ * M) := by
  exact s.norm_averagingSource_le_of_short_rows hrow hn (by omega) haa hy hy₁ hM hA hx μ

variable (N) in
/-- The averaging estimate of Supplement `prop:form-defect` on a local sequence, with the chart
available within three spacings of run A's fine lattice around the first domain. The bound holds
on the extra shell and the first shared shell, for every form and every `L ≥ 3`, down to the
separation product `R M = L`. The threshold depends on `N` and `L = 2h + 1` only. -/
theorem exists_norm_averagingSource_le_of_short_margin [NeZero N] (h : ℕ) (hh : 1 ≤ h) :
    ∃ α : ℝ, 0 < α ∧ ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT (S.k + 1) l) →
      S.L ≤ S.R * S.L ^ S.mM →
      ∀ (G : GaugeGroup N) j Q U, SmallOn G s.fine j Q U α 0 →
      (∀ t ∈ s.E, ∀ z, dist (s.fine.ef z) t ≤ 3 * sp S.L s.fine.k 1 → z ∈ Q) →
      ∀ (aa : ℝ), 0 ≤ aa → ∀ (A : Form1 N (SequenceAverages.N0 s.fine)),
      ∀ y ∈ detB s.fine.toDomSeq, s.fine.toDomSeq.sc y ≤ 1 → ∀ M : ℝ, 0 ≤ M →
      (∀ μ z, z ∈ shellSites s.fine y → ‖A μ z‖ ≤ M) →
      ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y, ∀ μ,
        sp S.L s.fine.k (s.fine.toDomSeq.sc y) * ‖s.averagingSource U aa A μ x‖ ≤
          32 * N * (S.L : ℝ) ^ 4 * aa * ((sp S.L s.fine.k (s.fine.toDomSeq.sc y))⁻¹ * M) := by
  classical
  obtain ⟨c₀, hc₀, hQ⟩ := WalkLocalTransports.Qat_small_le (RetainedUnit.unitaryGauge (N := N))
    RetainedUnit.unitaryGauge_isClosed h hh
  refine ⟨c₀ / 2, by positivity, ?_⟩
  intro S hS' s hn hR G j Q U hs hmargin aa haa A y hy hy1 M hM hA x hx μ
  have hsw := hs.exists_unitary_chart.1
  -- the blocks of a row of order one lie near the first domain
  have hrow (c : LBond s.fine) (hc : c.scale = 1) (B : Form1 N (SequenceAverages.N0 s.fine)) :
      ‖Qseq s.fine (fun _ ↦ True) logM U B c‖ ≤ 2 * (((s.fine.L : ℝ) ^ c.scale) ^ 4)⁻¹ *
        ∑ b ∈ layerAverageSupport s.fine c, ‖B b.2 b.1‖ := by
    rw [qseq_rowIndex]
    refine hQ s.fine hS' hn (rowIndex_mem s.fine c) (by positivity) le_rfl
      (α := 2 * (c₀ / 2)) (by linarith) (by omega) hsw U
      (fun _ _ _ _ ↦ by rw [AverageHolo.moveC_zero]) (fun z hz ↦ ?_) B
    obtain ⟨t, ht, hzt⟩ := s.exists_mem_E_dist_le c hc hz
    exact hmargin t ht z hzt
  exact s.norm_averagingSource_le_of_short_rows hrow hn hR haa hy hy1 hM hA hx μ

variable (N) in
/-- The case `2 L ≤ R M` of `exists_norm_averagingSource_le_of_short_margin`
(Supplement `prop:form-defect`). -/
theorem exists_norm_averagingSource_le_of_margin [NeZero N] (h : ℕ) (hh : 1 ≤ h) :
    ∃ α : ℝ, 0 < α ∧ ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT (S.k + 1) l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (G : GaugeGroup N) j Q U, SmallOn G s.fine j Q U α 0 →
      (∀ t ∈ s.E, ∀ z, dist (s.fine.ef z) t ≤ 3 * sp S.L s.fine.k 1 → z ∈ Q) →
      ∀ (aa : ℝ), 0 ≤ aa → ∀ (A : Form1 N (SequenceAverages.N0 s.fine)),
      ∀ y ∈ detB s.fine.toDomSeq, s.fine.toDomSeq.sc y ≤ 1 → ∀ M : ℝ, 0 ≤ M →
      (∀ μ z, z ∈ shellSites s.fine y → ‖A μ z‖ ≤ M) →
      ∀ x ∈ Blk s.fine.toDomSeq (s.fine.toDomSeq.sc y) y, ∀ μ,
        sp S.L s.fine.k (s.fine.toDomSeq.sc y) * ‖s.averagingSource U aa A μ x‖ ≤
          32 * N * (S.L : ℝ) ^ 4 * aa * ((sp S.L s.fine.k (s.fine.toDomSeq.sc y))⁻¹ * M) := by
  obtain ⟨α, hα, H⟩ := exists_norm_averagingSource_le_of_short_margin N h hh
  exact ⟨α, hα, fun S hS s hn hR ↦ H S hS s hn (by omega)⟩

end Lattices.SeqDom.IsLocalShift

end CoreLean
