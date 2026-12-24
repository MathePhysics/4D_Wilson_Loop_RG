module

public import CoreLean.BlockFormBumpEntries
public import CoreLean.SFTwoLayersFine
public import CoreLean.FunctionField

@[expose] public section

/-! The weighted Schur bounds for the actual averaging error kernels.
The source centre lies in the cell of an endpoint of the row bond. -/

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceAverages SequenceIndex SFBounds SmallFieldBlocks Blocks

variable (S : SeqDom) {N : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private noncomputable def fineTerminal (c : LBond S) : Fine :=
  ynext S c.scale (initialFine S c) c.1.2.2

private lemma centerFine_endpoint (c : LBond S) :
    crd S 0 (center S c) = initialFine S c ∨ crd S 0 (center S c) = fineTerminal S c := by
  classical
  by_cases h : c.1.2.1 ∈ S.Ω c.scale
  · exact Or.inl (by simp [center, h, initialFine])
  · apply Or.inr
    apply emb_injective S.Lpos (N0_eq S)
    change S.ef (crd S 0 (center S c)) = S.ef (fineTerminal S c)
    rw [ef_crd0 S (T_zero_of_mem S (center_mem_lattice S c))]
    unfold fineTerminal
    rw [ef_ynext, ef_initialFine]
    simp [center, h, SeqDom.bend, SeqDom.shj]

private lemma eq_of_initial_dir {c d : LBond S} (hs : c.scale = d.scale)
    (hi : c.1.2.2 = d.1.2.2) (he : initialFine S c = initialFine S d) : c = d := by
  have hp := congrArg S.ef he
  rw [ef_initialFine, ef_initialFine] at hp
  exact Subtype.ext (Prod.ext hs (Prod.ext hp hi))

private lemma eq_of_terminal_dir {c d : LBond S} (hs : c.scale = d.scale)
    (hi : c.1.2.2 = d.1.2.2) (he : fineTerminal S c = fineTerminal S d) : c = d := by
  apply eq_of_initial_dir S hs hi
  simp only [fineTerminal, ynext] at he
  rw [hs, hi] at he
  exact add_right_cancel he

/-- Each prescribed site at a fixed scale is incident to at most eight
positive bonds, counted by their direction and by which endpoint is prescribed. -/
private theorem card_bonds_at_sites (j : ℕ) (P : Finset Fine) (A : Finset (LBond S))
    (hA : ∀ c ∈ A, c.scale = j ∧ (initialFine S c ∈ P ∨ fineTerminal S c ∈ P)) :
    A.card ≤ 8 * P.card := by
  classical
  let key (c : LBond S) : Fine × (Fin 4 × Bool) :=
    (if initialFine S c ∈ P then initialFine S c else fineTerminal S c,
      c.1.2.2, decide (initialFine S c ∈ P))
  have hc : A.card ≤ (P ×ˢ (Finset.univ : Finset (Fin 4 × Bool))).card := by
    refine Finset.card_le_card_of_injOn key ?_ ?_
    · intro c hc
      have h := (hA c hc).2
      by_cases hi : initialFine S c ∈ P
      · simp [key, hi]
      · have hter := h.resolve_left hi
        simp [key, hi, hter]
    · intro c hc d hd he
      have cs := (hA c hc).1
      have ds := (hA d hd).1
      have hj := cs.trans ds.symm
      have he₀ := congrArg (fun q : Fine × (Fin 4 × Bool) => q.1) he
      have he₁ := congrArg (fun q : Fine × (Fin 4 × Bool) => q.2.1) he
      have he₂ := congrArg (fun q : Fine × (Fin 4 × Bool) => q.2.2) he
      change c.1.2.2 = d.1.2.2 at he₁
      by_cases hi : initialFine S c ∈ P
      · have hd' : initialFine S d ∈ P := by simpa [key, hi] using he₂.symm
        exact eq_of_initial_dir S hj he₁ (by simpa [key, hi, hd'] using he₀)
      · have hd' : initialFine S d ∉ P := by simpa [key, hi] using he₂.symm
        exact eq_of_terminal_dir S hj he₁ (by simpa [key, hi, hd'] using he₀)
  simpa [Finset.card_product, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using hc

private noncomputable def subCenters (j : ℕ) (y : Fine) : Finset Fine := by
  classical
  exact (Blk S.toDomSeq (j + 1) y).filter (InLat S.L j)

private lemma mem_subCenters {j : ℕ} {y x : Fine} :
    x ∈ subCenters S j y ↔ x ∈ Blk S.toDomSeq (j + 1) y ∧ InLat S.L j x := by
  classical
  simp [subCenters]

private def offsetCode (j : ℕ) (y x : Fine) : Fin 4 → ℕ :=
  fun i => ((x i - y i).valMinAbs / ((S.L ^ j : ℕ) : ℤ) + (half S.L 1 : ℤ)).toNat

private lemma offsetCode_rep {j : ℕ} (hj : j + 1 ≤ S.k)
    {y x : Fine} (hy : InLat S.L (j + 1) y) (hx : x ∈ subCenters S j y) (i : Fin 4) :
    ((S.L ^ j : ℕ) : ℤ) * ((x i - y i).valMinAbs / ((S.L ^ j : ℕ) : ℤ)) =
      (x i - y i).valMinAbs := by
  have hl := (mem_subCenters S |>.mp hx).2 i
  have hyl : IsMul (S.L ^ j) (y i) := by
    have h := hy i
    rw [pow_succ] at h
    exact h.of_mul
  have hj' : j ≤ S.toDomSeq.k := by simpa using (show j ≤ S.k by omega)
  have hN : S.L ^ j ∣ SequenceAverages.N0 S := (S.toDomSeq).dvd_N hj'
  have hd := (hl.sub hyl).dvd_valMinAbs hN
  rw [mul_comm, Int.ediv_mul_cancel hd]

private lemma offsetCode_bounds {j : ℕ} (hj : j + 1 ≤ S.k)
    {y x : Fine} (hy : InLat S.L (j + 1) y) (hx : x ∈ subCenters S j y) (i : Fin 4) :
    0 ≤ (x i - y i).valMinAbs / ((S.L ^ j : ℕ) : ℤ) + (half S.L 1 : ℤ) ∧
      offsetCode S j y x i < S.L := by
  let m := (x i - y i).valMinAbs
  let d : ℤ := (S.L ^ j : ℕ)
  let q := m / d
  let r : ℤ := half S.L 1
  let h : ℤ := half S.L j
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (pow_pos S.Lpos j)
  have hdq : d * q = m := offsetCode_rep S hj hy hx i
  have hhalf : (half S.L (j + 1) : ℤ) = d * r + h := by
    dsimp only [d, r, h]
    exact_mod_cast half_succ' S j
  have hn : h < d := by
    have hnat := two_half_add_one S.L_odd j
    dsimp only [h, d]
    exact_mod_cast (show half S.L j < S.L ^ j by omega)
  have hv := cd_le_of_mem (S := S.toDomSeq) (mem_subCenters S |>.mp hx).1 i
  change m.natAbs ≤ half S.L (j + 1) at hv
  have hm₀ : -(half S.L (j + 1) : ℤ) ≤ m := by omega
  have hm₁ : m ≤ (half S.L (j + 1) : ℤ) := by omega
  have hq₀ : -r ≤ q := by
    by_contra hh
    have hp := mul_le_mul_of_nonneg_left (show q ≤ -r - 1 by omega) hd.le
    rw [hdq] at hp
    nlinarith only [hm₀, hp, hhalf, hn]
  have hq₁ : q ≤ r := by
    by_contra hh
    have hp := mul_le_mul_of_nonneg_left (show r + 1 ≤ q by omega) hd.le
    rw [hdq] at hp
    nlinarith only [hm₁, hp, hhalf, hn]
  have hr : (2 : ℤ) * r + 1 = S.L := by
    dsimp only [r]
    exact_mod_cast (show 2 * half S.L 1 + 1 = S.L by
      simpa only [pow_one] using two_half_add_one S.L_odd 1)
  change 0 ≤ q + r ∧ (q + r).toNat < S.L
  omega

/-- A coarse cell has at most `L^4` centres of the next finer lattice. -/
private theorem card_subCenters {j : ℕ} (hj : j + 1 ≤ S.k) {y : Fine}
    (hy : InLat S.L (j + 1) y) : (subCenters S j y).card ≤ S.L ^ 4 := by
  classical
  rw [← DiscretePoincare.card_box 4 S.L]
  refine Finset.card_le_card_of_injOn (offsetCode S j y) ?_ ?_
  · intro x hx
    simp only [DiscretePoincare.box, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => (offsetCode_bounds S hj hy hx i).2
  · intro x hx z hz he
    funext i
    have hx' := (offsetCode_bounds S hj hy hx i).1
    have hz' := (offsetCode_bounds S hj hy hz i).1
    have h := congrFun he i
    unfold offsetCode at h
    have hq : (x i - y i).valMinAbs / ((S.L ^ j : ℕ) : ℤ) =
        (z i - y i).valMinAbs / ((S.L ^ j : ℕ) : ℤ) := by omega
    have hval := (offsetCode_rep S hj hy hx i).symm.trans
      ((congrArg (((S.L ^ j : ℕ) : ℤ) * ·) hq).trans (offsetCode_rep S hj hy hz i))
    have hsub := ZMod.valMinAbs_inj.mp hval
    simpa only [sub_add_cancel] using congrArg (· + y i) hsub

noncomputable def raisingRow (U : Config N (SequenceAverages.N0 S)) (b : LBond S) :
    Finset (LBond S) := by
  classical
  exact Finset.univ.filter fun c => raisingEntry S U b c ≠ 0

noncomputable def raisingColumn (U : Config N (SequenceAverages.N0 S)) (c : LBond S) :
    Finset (LBond S) := by
  classical
  exact Finset.univ.filter fun b => raisingEntry S U b c ≠ 0

private lemma raisingEntry_nonzero (U : Config N (SequenceAverages.N0 S)) (b c : LBond S)
    (h : raisingEntry S U b c ≠ 0) :
    c.scale + 1 = b.scale ∧ ∃ Z, averagedBump S U b c Z ≠ 0 := by
  have hs : c.scale + 1 = b.scale := by
    by_contra hh
    exact h (by simp [raisingEntry, hh])
  refine ⟨hs, ?_⟩
  by_contra hh
  apply h
  apply LinearMap.ext
  intro Z
  change raisingEntry S U b c Z = 0
  rw [raisingEntry_apply_of_next S U b c hs]
  by_contra hz
  exact hh ⟨Z, hz⟩

/-- A fixed source can contribute to at most eight rows of the next scale.
All those row bonds pass through the same coarse centre. -/
theorem raisingColumn_card_active [NeZero N]
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (c : LBond S) :
    (raisingColumn S U c).card ≤ 8 := by
  classical
  let p := cen S.L (c.scale + 1) (crd S 0 (center S c))
  have h := card_bonds_at_sites S (c.scale + 1) {p} (raisingColumn S U c) (by
    intro b hb
    have hh : raisingEntry S U b c ≠ 0 := by simpa [raisingColumn] using hb
    obtain ⟨hs, Z, hZ⟩ := raisingEntry_nonzero S U b c hh
    have hp := raising_center_coarse_active S hn U b c Z hs hZ
    refine ⟨hs.symm, ?_⟩
    rw [← hs] at hp
    rcases hp with hp | hp
    · exact Or.inl (Finset.mem_singleton.mpr hp.symm)
    · exact Or.inr (Finset.mem_singleton.mpr (by simpa only [fineTerminal, ← hs] using hp.symm)))
  simpa using h

/-- Version with a bound on the whole sequence of levels. -/
theorem raisingColumn_card [NeZero N]
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (c : LBond S) :
    (raisingColumn S U c).card ≤ 8 := by
  exact raisingColumn_card_active S (fun l _ => hn l) U c
-- The cell-incidence proof unfolds the dependent lattice and bond indices.
/-- The nonzero raising entries of a row number at most `16 L^4`. The
source centre belongs to one of the two row cells and the source bond
is specified by an endpoint, direction and orientation relative to it. -/
theorem raisingRow_card_active [NeZero N]
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b : LBond S) :
    (raisingRow S U b).card ≤ 16 * S.L ^ 4 := by
  classical
  by_cases h0 : b.scale = 0
  · have he : raisingRow S U b = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro c hc
      have hh : raisingEntry S U b c ≠ 0 := by simpa [raisingRow] using hc
      have hs := (raisingEntry_nonzero S U b c hh).1
      omega
    simp [he]
  let j := b.scale - 1
  have hjs : j + 1 = b.scale := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)
  have hj : j + 1 ≤ S.k := hjs ▸ b.property.1
  let L := subCenters S j (initialFine S b)
  let R := subCenters S j (fineTerminal S b)
  let P := L ∪ R
  have hL : L.card ≤ S.L ^ 4 := by
    apply card_subCenters S hj
    rw [hjs]
    exact initialFine_inLat S b
  have hR : R.card ≤ S.L ^ 4 := by
    apply card_subCenters S hj
    rw [hjs]
    exact inLat_ynext S (initialFine_inLat S b) _
  have hP : P.card ≤ 2 * S.L ^ 4 :=
    (Finset.card_union_le _ _).trans (by omega)
  have h := card_bonds_at_sites S j P (raisingRow S U b) (by
    intro c hc
    have hh : raisingEntry S U b c ≠ 0 := by simpa [raisingRow] using hc
    obtain ⟨hs, Z, hZ⟩ := raisingEntry_nonzero S U b c hh
    have hr : c.scale = j := by omega
    have hp := raising_center_coarse_active S hn U b c Z hs hZ
    have hlat : InLat S.L j (crd S 0 (center S c)) := by
      rw [← hr]
      exact center_fine_inLat S c
    have hsite : crd S 0 (center S c) ∈ P := by
      rcases hp with hl | hr'
      · apply Finset.mem_union_left
        apply (mem_subCenters S).mpr
        refine ⟨?_, hlat⟩
        simp only [Blk, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa only [SeqDom.toDomSeq_L, hjs] using hl
      · apply Finset.mem_union_right
        apply (mem_subCenters S).mpr
        refine ⟨?_, hlat⟩
        simp only [Blk, Finset.mem_filter, Finset.mem_univ, true_and, hjs, SeqDom.toDomSeq_L]
        exact hr'
    rcases centerFine_endpoint S c with he | he
    · rw [he] at hsite
      exact ⟨hr, Or.inl hsite⟩
    · rw [he] at hsite
      exact ⟨hr, Or.inr hsite⟩)
  omega

/-- Version with a bound on the whole sequence of levels. -/
theorem raisingRow_card [NeZero N]
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b : LBond S) :
    (raisingRow S U b).card ≤ 16 * S.L ^ 4 := by
  exact raisingRow_card_active S (fun l _ => hn l) U b

open scoped Matrix.Norms.L2Operator

local notation "E" => EuclideanSpace ℂ (Fin N × Fin N)

private noncomputable def weightedEntry (K : LBond S → LBond S → Mat →ₗ[ℂ] Mat)
    (b c : LBond S) : E →L[ℂ] E :=
  ((b.ac / c.ac : ℝ) : ℂ) •
    (flat (N := N)).toLinearMap.toContinuousLinearMap.comp
      ((K b c).toContinuousLinearMap.comp
        (flat (N := N)).symm.toLinearMap.toContinuousLinearMap)

private lemma weightedEntry_zero (K : LBond S → LBond S → Mat →ₗ[ℂ] Mat) {b c : LBond S}
    (h : K b c = 0) : weightedEntry S K b c = 0 := by
  apply ContinuousLinearMap.ext
  intro v
  change ((b.ac / c.ac : ℝ) : ℂ) • flat (K b c (flat.symm v)) = 0
  rw [h, LinearMap.zero_apply, map_zero, smul_zero]

private lemma weightedEntry_on_data (K : LBond S → LBond S → Mat →ₗ[ℂ] Mat)
    (b c : LBond S) (Z : Mat) :
    weightedEntry S K b c ((c.ac : ℂ) • flat Z) = (b.ac : ℂ) • flat (K b c Z) := by
  change ((b.ac / c.ac : ℝ) : ℂ) • flat
    (K b c (flat.symm ((c.ac : ℂ) • flat Z))) = _
  rw [map_smul, LinearEquiv.symm_apply_apply, map_smul, map_smul, smul_smul,
    ← Complex.ofReal_mul, div_mul_cancel₀ _ (LBond.ac_pos c).ne']

open scoped Classical in
private theorem weighted_schur [NeZero N] (K : LBond S → LBond S → Mat →ₗ[ℂ] Mat)
    {e C : ℝ} (he : 0 ≤ e) (nR nC : ℕ) (hK : ∀ b c, ‖weightedEntry S K b c‖ ≤ e)
    (hrow : ∀ b, (Finset.univ.filter fun c => K b c ≠ 0).card ≤ nR)
    (hcol : ∀ c, (Finset.univ.filter fun b => K b c ≠ 0).card ≤ nC)
    (hconst : Real.sqrt (nR * e * (nC * e)) ≤ C) (ν : LBond S → Mat) :
    Real.sqrt (∑ b, b.ac ^ 2 * hs2 (∑ c, K b c (ν c))) ≤
      C * Real.sqrt (∑ c, c.ac ^ 2 * hs2 (ν c)) := by
  let f (c : LBond S) : E := (c.ac : ℂ) • flat (ν c)
  have hr (b : LBond S) : (Finset.univ.filter fun c => ‖weightedEntry S K b c‖ ≠ 0).card ≤ nR := by
    refine (Finset.card_le_card ?_).trans (hrow b)
    intro c hc
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.mp hc).2 ?_⟩
    rw [weightedEntry_zero S K h, norm_zero]
  have hc (c : LBond S) : (Finset.univ.filter fun b => ‖weightedEntry S K b c‖ ≠ 0).card ≤ nC := by
    refine (Finset.card_le_card ?_).trans (hcol c)
    intro b hb
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, fun h => (Finset.mem_filter.mp hb).2 ?_⟩
    rw [weightedEntry_zero S K h, norm_zero]
  have hschur := FunctionField.schur_count (weightedEntry S K) he nR nC hK hr hc f
  have hsum (b : LBond S) : (∑ c, weightedEntry S K b c (f c)) =
      (b.ac : ℂ) • flat (∑ c, K b c (ν c)) := by
    simp only [f, weightedEntry_on_data, map_sum, Finset.smul_sum]
  have hnorm (b : LBond S) (Z : Mat) : ‖(b.ac : ℂ) • flat Z‖ ^ 2 =
      (N : ℝ) * (b.ac ^ 2 * hs2 Z) := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (LBond.ac_pos b), norm_flat,
      mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), hs_sq]
    ring
  have hfinal := hschur.trans (mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _))
  simp only [hsum, f, hnorm, ← Finset.mul_sum, Real.sqrt_mul (Nat.cast_nonneg N)] at hfinal
  have hN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  apply (mul_le_mul_iff_right₀ hN).mp
  simpa only [mul_left_comm, mul_comm, mul_assoc] using hfinal

/-- The weighted `ℓ²` bound on the actual scale-raising error in the
function-field identity, with bump constant `Cφ = 1280`. -/
theorem raisingError_weighted_bound_active [NeZero N] {G : GaugeGroup N}
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    {CQ : ℝ} (hCQ : 0 ≤ CQ)
    (hQ : ∀ (A : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U A q‖ ≤ CQ * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ e ∈ Bq S q.1 q.2.1 q.2.2, ‖A e.2 e.1‖)
    (ν : LBond S → Mat) :
    Real.sqrt (∑ b, b.ac ^ 2 * hs2 (raisingError S U ν b)) ≤
      (4 * Real.sqrt N * CQ * 1280) * Real.sqrt (∑ c, c.ac ^ 2 * hs2 (ν c)) := by
  classical
  let e := Real.sqrt N * (S.L : ℝ) * CQ * 1280 * (S.L : ℝ)⁻¹ ^ 4
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hK (b c : LBond S) : ‖weightedEntry S (raisingEntry S U) b c‖ ≤ e := by
    by_cases hs : c.scale + 1 = b.scale
    · apply ContinuousLinearMap.opNorm_le_bound _ he
      intro v
      let Z : Mat := flat.symm v
      have hratio : b.ac / c.ac = S.L := by
        change sp S.L S.k b.scale / sp S.L S.k c.scale = _
        rw [← hs, SeqDom.sp_succ]
        exact mul_div_cancel_right₀ _ (LBond.ac_pos c).ne'
      have hZ : ‖Z‖ ≤ ‖v‖ := by
        have hflat : flat Z = v := LinearEquiv.apply_symm_apply _ _
        simpa only [← norm_flat, hflat] using opNorm_le_sqrt_mul_hs Z
      change ‖((b.ac / c.ac : ℝ) : ℂ) • flat (raisingEntry S U b c Z)‖ ≤ e * ‖v‖
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hratio, abs_of_nonneg (by positivity),
        norm_flat, raisingEntry_apply_of_next S U b c hs]
      calc
        _ ≤ (S.L : ℝ) * (Real.sqrt N * ‖averagedBump S U b c Z‖) := by
          gcongr
          exact hs_le_opNorm (NeZero.pos N) _
        _ ≤ (S.L : ℝ) * (Real.sqrt N * (CQ * 1280 * ((S.L : ℝ) ^ 4)⁻¹ * ‖Z‖)) := by
          gcongr
          exact raisingEntry_bound S U hU hCQ hQ b c hs Z
        _ ≤ e * ‖v‖ := by
          rw [← inv_pow]
          calc
            _ ≤ (S.L : ℝ) * (Real.sqrt N * (CQ * 1280 * (S.L : ℝ)⁻¹ ^ 4 * ‖v‖)) := by
              gcongr
            _ = _ := by dsimp [e]; ring
    · rw [weightedEntry_zero S (raisingEntry S U) (by simp [raisingEntry, hs]), norm_zero]
      exact he
  have hconst : Real.sqrt (((16 * S.L ^ 4 : ℕ) : ℝ) * e * ((8 : ℝ) * e)) ≤
      4 * Real.sqrt N * CQ * 1280 := by
    push_cast
    exact FunctionField.constant_one hL (Nat.cast_nonneg N) hCQ (by norm_num)
  simpa only [raisingError_apply] using weighted_schur S (raisingEntry S U) he
    (16 * S.L ^ 4) 8 hK (raisingRow_card_active S hn U) (raisingColumn_card_active S hn U) hconst ν

/-- Version with a bound on the whole sequence of levels. -/
theorem raisingError_weighted_bound [NeZero N] {G : GaugeGroup N}
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    {CQ : ℝ} (hCQ : 0 ≤ CQ)
    (hQ : ∀ (A : Form1 N (SequenceAverages.N0 S)) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U A q‖ ≤ CQ * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ e ∈ Bq S q.1 q.2.1 q.2.2, ‖A e.2 e.1‖)
    (ν : LBond S → Mat) :
    Real.sqrt (∑ b, b.ac ^ 2 * hs2 (raisingError S U ν b)) ≤
      (4 * Real.sqrt N * CQ * 1280) * Real.sqrt (∑ c, c.ac ^ 2 * hs2 (ν c)) := by
  exact raisingError_weighted_bound_active S (fun l _ => hn l) U hU hCQ hQ ν

private lemma sameScaleEntry_support [NeZero N]
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b c : LBond S)
    (h : sameScaleEntry S U b c ≠ 0) :
    c.scale = b.scale ∧ (crd S 0 (center S c) = initialFine S b ∨
      crd S 0 (center S c) = fineTerminal S b) := by
  classical
  by_cases he : c = b
  · subst c
    exact ⟨rfl, centerFine_endpoint S b⟩
  have hs : c.scale = b.scale := by
    by_contra hh
    apply h
    apply LinearMap.ext
    intro Z
    rw [sameScaleEntry_apply, ite_eq_right hh, ite_eq_right he, sub_zero, LinearMap.zero_apply]
  have hnz : ∃ Z, averagedBump S U b c Z ≠ 0 := by
    by_contra hh
    apply h
    apply LinearMap.ext
    intro Z
    rw [sameScaleEntry_apply, ite_eq_left hs, ite_eq_right he, sub_zero, LinearMap.zero_apply]
    by_contra hz
    exact hh ⟨Z, hz⟩
  obtain ⟨Z, hZ⟩ := hnz
  rcases averagedBump_support_active S hRM hn U b c Z hZ with ⟨_, hcen | hcen⟩ | ⟨hi, _⟩
  · exact ⟨hs, Or.inl (congrArg (crd S 0) hcen)⟩
  · refine ⟨hs, Or.inr ?_⟩
    apply emb_injective S.Lpos (N0_eq S)
    change S.ef (crd S 0 (center S c)) = S.ef (fineTerminal S b)
    rw [ef_crd0 S (T_zero_of_mem S (center_mem_lattice S c)), hcen, fineTerminal,
      ef_ynext, ef_initialFine]
    rfl
  · omega

open scoped Classical in
/-- A column of the actual same-scale error has at most eight nonzero entries. -/
theorem sameScaleColumn_card_active [NeZero N]
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (c : LBond S) :
    (Finset.univ.filter fun b => sameScaleEntry S U b c ≠ 0).card ≤ 8 := by
  classical
  let p := crd S 0 (center S c)
  have h := card_bonds_at_sites S c.scale {p}
    (Finset.univ.filter fun b => sameScaleEntry S U b c ≠ 0) (by
      intro b hb
      obtain ⟨hs, hin | hin⟩ := sameScaleEntry_support S hRM hn U b c (Finset.mem_filter.mp hb).2
      · exact ⟨hs.symm, Or.inl (Finset.mem_singleton.mpr hin.symm)⟩
      · exact ⟨hs.symm, Or.inr (Finset.mem_singleton.mpr hin.symm)⟩)
  simpa using h

open scoped Classical in
/-- Version with a bound on the whole sequence of levels. -/
theorem sameScaleColumn_card [NeZero N]
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (c : LBond S) :
    (Finset.univ.filter fun b => sameScaleEntry S U b c ≠ 0).card ≤ 8 := by
  exact sameScaleColumn_card_active S hRM (fun l _ => hn l) U c

open scoped Classical in
/-- A row of the actual same-scale error has at most sixteen nonzero entries. -/
theorem sameScaleRow_card_active [NeZero N]
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b : LBond S) :
    (Finset.univ.filter fun c => sameScaleEntry S U b c ≠ 0).card ≤ 16 := by
  classical
  let P : Finset Fine := {initialFine S b, fineTerminal S b}
  have hP : P.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  have h := card_bonds_at_sites S b.scale P
    (Finset.univ.filter fun c => sameScaleEntry S U b c ≠ 0) (by
      intro c hc
      obtain ⟨hs, hin⟩ := sameScaleEntry_support S hRM hn U b c (Finset.mem_filter.mp hc).2
      have hp : crd S 0 (center S c) ∈ P := by simpa [P] using hin
      rcases centerFine_endpoint S c with he | he
      · exact ⟨hs, Or.inl (he ▸ hp)⟩
      · exact ⟨hs, Or.inr (he ▸ hp)⟩)
  omega

open scoped Classical in
/-- Version with a bound on the whole sequence of levels. -/
theorem sameScaleRow_card [NeZero N]
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (b : LBond S) :
    (Finset.univ.filter fun c => sameScaleEntry S U b c ≠ 0).card ≤ 16 := by
  exact sameScaleRow_card_active S hRM (fun l _ => hn l) U b

/-- The weighted same-scale Schur bound from the positive-scale entry
estimate. The weight cancels within each scale and the scale-zero entries vanish. -/
theorem sameScaleError_weighted_bound_active [NeZero N]
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) {C3 εp : ℝ} (hC3 : 0 ≤ C3) (hεp : 0 ≤ εp)
    (hentry : ∀ b c : LBond S, 0 < b.scale → c.scale = b.scale → ∀ Z : Mat,
      ‖sameScaleEntry S U b c Z‖ ≤
        (19 * Real.sqrt N * (C3 + 192) * 1280 * (S.L : ℝ) ^ 2 * εp) * ‖Z‖)
    (ν : LBond S → Mat) :
    Real.sqrt (∑ b, b.ac ^ 2 * hs2 (sameScaleError S U ν b)) ≤
      (304 * N * 1280 * (C3 + 192) * (S.L : ℝ) ^ 2 * εp) *
        Real.sqrt (∑ c, c.ac ^ 2 * hs2 (ν c)) := by
  classical
  let a := 19 * Real.sqrt N * (C3 + 192) * 1280 * (S.L : ℝ) ^ 2 * εp
  let e := Real.sqrt N * a
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have he : 0 ≤ e := mul_nonneg (Real.sqrt_nonneg _) ha
  have hK (b c : LBond S) : ‖weightedEntry S (sameScaleEntry S U) b c‖ ≤ e := by
    by_cases hz : sameScaleEntry S U b c = 0
    · rw [weightedEntry_zero S (sameScaleEntry S U) hz, norm_zero]
      exact he
    have hs := (sameScaleEntry_support S hRM hn U b c hz).1
    have hb : 0 < b.scale := Nat.pos_of_ne_zero fun h => hz (sameScaleEntry_scale_zero S U b c h)
    have hratio : b.ac / c.ac = 1 := by
      change sp S.L S.k b.scale / sp S.L S.k c.scale = 1
      rw [hs]
      exact div_self (LBond.ac_pos b).ne'
    apply ContinuousLinearMap.opNorm_le_bound _ he
    intro v
    let Z : Mat := flat.symm v
    have hZ : ‖Z‖ ≤ ‖v‖ := by
      have hflat : flat Z = v := LinearEquiv.apply_symm_apply _ _
      simpa only [← norm_flat, hflat] using opNorm_le_sqrt_mul_hs Z
    change ‖((b.ac / c.ac : ℝ) : ℂ) • flat (sameScaleEntry S U b c Z)‖ ≤ e * ‖v‖
    rw [hratio, Complex.ofReal_one, one_smul, norm_flat]
    calc
      _ ≤ Real.sqrt N * ‖sameScaleEntry S U b c Z‖ := by
        gcongr
        exact hs_le_opNorm (NeZero.pos N) _
      _ ≤ Real.sqrt N * (a * ‖Z‖) := by
        gcongr
        exact hentry b c hb hs Z
      _ ≤ e * ‖v‖ := by
        simpa only [e, mul_assoc] using
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ ha) (Real.sqrt_nonneg (N : ℝ))
  have hconst : Real.sqrt (16 * e * (8 * e)) ≤
      304 * N * 1280 * (C3 + 192) * (S.L : ℝ) ^ 2 * εp :=
    FunctionField.constant_zero (Nat.cast_nonneg N) hC3 (by norm_num) hεp
  simpa only [sameScaleError_apply, Nat.cast_ofNat] using weighted_schur S (sameScaleEntry S U) he
    16 8 hK (sameScaleRow_card_active S hRM hn U) (sameScaleColumn_card_active S hRM hn U) (by simpa using hconst) ν

/-- Version with a bound on the whole sequence of levels. -/
theorem sameScaleError_weighted_bound [NeZero N]
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) {C3 εp : ℝ} (hC3 : 0 ≤ C3) (hεp : 0 ≤ εp)
    (hentry : ∀ b c : LBond S, 0 < b.scale → c.scale = b.scale → ∀ Z : Mat,
      ‖sameScaleEntry S U b c Z‖ ≤
        (19 * Real.sqrt N * (C3 + 192) * 1280 * (S.L : ℝ) ^ 2 * εp) * ‖Z‖)
    (ν : LBond S → Mat) :
    Real.sqrt (∑ b, b.ac ^ 2 * hs2 (sameScaleError S U ν b)) ≤
      (304 * N * 1280 * (C3 + 192) * (S.L : ℝ) ^ 2 * εp) *
        Real.sqrt (∑ c, c.ac ^ 2 * hs2 (ν c)) := by
  exact sameScaleError_weighted_bound_active S hRM (fun l _ => hn l) U hC3 hεp hentry ν

end LayerBump
end BlockFormDirichlet
end CoreLean

